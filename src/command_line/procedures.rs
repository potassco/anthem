use {
    crate::{
        analyzing::{
            regularity::Regularity as _,
            stratification::{PrivateWeakStratification, Stratification, WeakStratification},
            tightness::Tightness,
        },
        command_line::{
            arguments::{
                Arguments, Command, Equivalence, Output, ParseAs, Property,
                SimplificationPortfolio, SimplificationStrategy, Translation,
            },
            files::Files,
        },
        convenience::{apply::Apply, compose::Compose},
        simplifying::fol::{classic::CLASSIC, ht::HT, intuitionistic::INTUITIONISTIC},
        syntax_tree::{asp, fol, Node as _},
        translating::{
            completion::completion,
            counterexample::external::{
                generate_external_counterexample_program, generate_guess_and_check_programs,
            },
            gamma::gamma,
            mu::mu,
            natural::natural,
            tau_star::tau_star,
        },
        verifying::{
            prover::{vampire::Vampire, Prover, Report, Status, Success},
            task::{
                external_equivalence::ExternalEquivalenceTask,
                strong_equivalence::StrongEquivalenceTask, Task,
            },
        },
    },
    anyhow::{anyhow, Context, Result},
    clap::Parser as _,
    either::Either,
    indexmap::IndexSet,
    std::{fs::File, io::Write as _, time::Instant},
};

pub fn main() -> Result<()> {
    match Arguments::parse().command {
        Command::Analyze { property, input } => {
            match property {
                Property::Regularity => {
                    let program =
                        input.map_or_else(asp::Program::from_stdin, asp::Program::from_file)?;
                    let is_regular = program.is_regular();
                    println!("{is_regular}");
                }

                Property::Tightness => {
                    let program =
                        input.map_or_else(asp::Program::from_stdin, asp::Program::from_file)?;
                    let is_tight = program.is_tight();
                    println!("{is_tight}");
                }

                Property::Stratification => {
                    let program =
                        input.map_or_else(asp::Program::from_stdin, asp::Program::from_file)?;
                    let is_stratified = program.is_stratified();
                    println!("{is_stratified}");
                }

                Property::WeakStratification => {
                    let program =
                        input.map_or_else(asp::Program::from_stdin, asp::Program::from_file)?;
                    let is_weakly_stratified = program.is_weakly_stratified();
                    println!("{is_weakly_stratified}");
                }
            }

            Ok(())
        }

        Command::Falsify {
            direction,
            use_gc,
            save_files: out_dir,
            files,
        } => {
            let files =
                Files::sort(files).context("unable to sort the given files by their function")?;

            let left = asp::Program::from_file(
                files
                    .left()
                    .ok_or(anyhow!("no left program was provided"))?,
            )?;
            let right = asp::Program::from_file(
                files
                    .right()
                    .ok_or(anyhow!("no right program was provided"))?,
            )?;
            let user_guide = fol::UserGuide::from_file(
                files
                    .user_guide()
                    .ok_or(anyhow!("no user guide was provided"))?,
            )?;

            // TODO: could be optimised to only use guess and check in a specific direction
            // i.e. if only right is not private weakly stratified we only need guess and check for the left -> right direction

            // determine if guess and check procedure is required by programs
            let mut needs_guess_and_check = false;
            if !left.is_private_weakly_stratified(&user_guide) {
                println!("the left program is not private weakly stratified\n{left}");
                needs_guess_and_check = true;
            }
            if !right.is_private_weakly_stratified(&user_guide) {
                println!("the right program is not private weakly stratified\n{right}");
                needs_guess_and_check = true;
            }

            // determine whether guess and check is actually used
            // user set value (use_gc) overwrites needs_guess_and_check computed above
            let mut use_guess_and_check = false;
            if let Some(x) = use_gc {
                use_guess_and_check = x;
            } else if needs_guess_and_check {
                use_guess_and_check = true;
                println!(
                    "using the guess and check transformation (at least one program is not private weakly stratified)\n"
                )
            }

            struct NamedProgram {
                pub name: String,
                pub program: asp::Program,
            }

            let mut programs: Vec<NamedProgram> = vec![];

            if matches!(
                direction,
                fol::Direction::Forward | fol::Direction::Universal
            ) {
                if !use_guess_and_check {
                    let forward_program = generate_external_counterexample_program(
                        &user_guide,
                        left.clone(),
                        right.clone(),
                    );
                    programs.push(NamedProgram {
                        name: "forward".to_string(),
                        program: forward_program,
                    });
                } else {
                    let forward_programs =
                        generate_guess_and_check_programs(&user_guide, left.clone(), right.clone());
                    programs.push(NamedProgram {
                        name: "forward-guess".to_string(),
                        program: forward_programs.0,
                    });
                    programs.push(NamedProgram {
                        name: "forward-check".to_string(),
                        program: forward_programs.1,
                    });
                }
            }

            if matches!(
                direction,
                fol::Direction::Backward | fol::Direction::Universal
            ) {
                if !use_guess_and_check {
                    let backward_program =
                        generate_external_counterexample_program(&user_guide, right, left);

                    programs.push(NamedProgram {
                        name: "backward".to_string(),
                        program: backward_program,
                    });
                } else {
                    let backward_programs =
                        generate_guess_and_check_programs(&user_guide, right, left);
                    programs.push(NamedProgram {
                        name: "backward-guess".to_string(),
                        program: backward_programs.0,
                    });
                    programs.push(NamedProgram {
                        name: "backward-check".to_string(),
                        program: backward_programs.1,
                    });
                }
            }

            if let Some(out_dir) = out_dir {
                for p in programs {
                    let mut path = out_dir.clone();
                    path.push(format!("{}.lp", p.name));
                    let mut file = File::create(&path)
                        .with_context(|| format!("could not create file {}", path.display()))?;
                    write!(file, "#const n=0.\n{}", p.program)
                        .with_context(|| format!("could not write file {}", path.display()))?;
                    println!("saved file {}", path.display())
                }
            } else {
                for p in programs {
                    println!("% {}", p.name);
                    print!("#const n=0.\n{}", p.program)
                }
            };

            Ok(())
        }

        Command::Parse {
            r#as,
            output,
            input,
        } => {
            match r#as {
                ParseAs::Program => {
                    let program =
                        input.map_or_else(asp::Program::from_stdin, asp::Program::from_file)?;
                    match output {
                        Output::Debug => println!("{program:#?}"),
                        Output::Default => print!("{program}"),
                    }
                }
                ParseAs::Theory => {
                    let theory =
                        input.map_or_else(fol::Theory::from_stdin, fol::Theory::from_file)?;
                    match output {
                        Output::Debug => println!("{theory:#?}"),
                        Output::Default => print!("{theory}"),
                    }
                }
                ParseAs::Specification => {
                    let specification = input.map_or_else(
                        fol::Specification::from_stdin,
                        fol::Specification::from_file,
                    )?;
                    match output {
                        Output::Debug => println!("{specification:#?}"),
                        Output::Default => print!("{specification}"),
                    }
                }
                ParseAs::UserGuide => {
                    let user_guide =
                        input.map_or_else(fol::UserGuide::from_stdin, fol::UserGuide::from_file)?;
                    match output {
                        Output::Debug => println!("{user_guide:#?}"),
                        Output::Default => print!("{user_guide}"),
                    }
                }
            };

            Ok(())
        }

        Command::Simplify {
            portfolio,
            strategy,
            input,
        } => {
            let mut simplification = match portfolio {
                SimplificationPortfolio::Classic => [INTUITIONISTIC, HT, CLASSIC].concat(),
                SimplificationPortfolio::Ht => [INTUITIONISTIC, HT].concat(),
                SimplificationPortfolio::Intuitionistic => [INTUITIONISTIC].concat(),
            }
            .into_iter()
            .compose();

            let theory = input.map_or_else(fol::Theory::from_stdin, fol::Theory::from_file)?;

            let simplified_theory: fol::Theory = theory
                .into_iter()
                .map(|formula| match strategy {
                    SimplificationStrategy::Shallow => simplification(formula),
                    SimplificationStrategy::Recursive => formula.apply(&mut simplification),
                    SimplificationStrategy::Fixpoint => formula.apply_fixpoint(&mut simplification),
                })
                .collect();

            print!("{simplified_theory}");

            Ok(())
        }

        Command::Translate { with, input } => {
            match with {
                Translation::Completion => {
                    let theory =
                        input.map_or_else(fol::Theory::from_stdin, fol::Theory::from_file)?;
                    let completed_theory = completion(theory, IndexSet::new())
                        .context("the given theory is not completable")?;
                    print!("{completed_theory}")
                }

                Translation::Gamma => {
                    let theory =
                        input.map_or_else(fol::Theory::from_stdin, fol::Theory::from_file)?;
                    let gamma_theory = gamma(theory);
                    print!("{gamma_theory}")
                }

                Translation::Mu => {
                    let program =
                        input.map_or_else(asp::Program::from_stdin, asp::Program::from_file)?;
                    let theory = mu(program);
                    print!("{theory}")
                }

                Translation::Natural => {
                    let program =
                        input.map_or_else(asp::Program::from_stdin, asp::Program::from_file)?;
                    let theory = natural(program).context("the given program is not regular")?;
                    print!("{theory}")
                }

                Translation::TauStar => {
                    let program =
                        input.map_or_else(asp::Program::from_stdin, asp::Program::from_file)?;
                    let theory = tau_star(program);
                    print!("{theory}")
                }
            }

            Ok(())
        }

        Command::Verify {
            equivalence,
            decomposition,
            direction,
            formula_representation,
            bypass_tightness,
            no_simplify,
            no_eq_break,
            no_proof_search,
            no_timing,
            time_limit,
            prover_instances,
            prover_cores,
            save_problems: out_dir,
            files,
        } => {
            let start_time = Instant::now();

            let files =
                Files::sort(files).context("unable to sort the given files by their function")?;

            let problems = match equivalence {
                Equivalence::Strong => StrongEquivalenceTask {
                    left: asp::Program::from_file(
                        files
                            .left()
                            .ok_or(anyhow!("no left program was provided"))?,
                    )?,
                    right: asp::Program::from_file(
                        files
                            .right()
                            .ok_or(anyhow!("no right program was provided"))?,
                    )?,
                    decomposition,
                    formula_representation,
                    direction,
                    simplify: !no_simplify,
                    break_equivalences: !no_eq_break,
                }
                .decompose()?
                .report_warnings(),

                Equivalence::External => ExternalEquivalenceTask {
                    specification: match files
                        .specification()
                        .ok_or(anyhow!("no specification was provided"))?
                    {
                        Either::Left(program) => Either::Left(asp::Program::from_file(program)?),
                        Either::Right(specification) => {
                            Either::Right(fol::Specification::from_file(specification)?)
                        }
                    },
                    program: asp::Program::from_file(
                        files.program().ok_or(anyhow!("no program was provided"))?,
                    )?,
                    user_guide: fol::UserGuide::from_file(
                        files
                            .user_guide()
                            .ok_or(anyhow!("no user guide was provided"))?,
                    )?,
                    proof_outline: files
                        .proof_outline()
                        .map(fol::Specification::from_file)
                        .unwrap_or_else(|| Ok(fol::Specification::empty()))?,
                    decomposition,
                    formula_representation,
                    direction,
                    bypass_tightness,
                    simplify: !no_simplify,
                    break_equivalences: !no_eq_break,
                }
                .decompose()?
                .report_warnings(),
            };

            if let Some(out_dir) = out_dir {
                for problem in &problems {
                    let mut path = out_dir.clone();
                    path.push(format!("{}.p", problem.name));
                    problem.to_file(path)?;
                }
            }

            if !no_proof_search {
                let prover = Vampire {
                    time_limit,
                    instances: prover_instances,
                    cores: prover_cores,
                };

                let problems = problems.into_iter().inspect(|problem| {
                    println!("> Proving {}...", problem.name);
                    println!("Axioms:");
                    for axiom in problem.axioms() {
                        println!("    {}", axiom.formula);
                    }
                    println!();
                    println!("Conjectures:");
                    for conjecture in problem.conjectures() {
                        println!("    {}", conjecture.formula);
                    }
                    println!();
                });

                let mut success = true;
                for result in prover.prove_all(problems) {
                    match result {
                        Ok(report) => match report.status() {
                            Ok(status) => {
                                println!(
                                    "> Proving {} ended with a SZS status",
                                    report.problem.name
                                );
                                print!("Status: {status}");
                                if !no_timing {
                                    print!(" ({} ms)", report.elapsed_time.as_millis())
                                }
                                println!();
                                if !matches!(status, Status::Success(Success::Theorem)) {
                                    success = false;
                                }
                            }
                            Err(error) => {
                                println!(
                                    "> Proving {} ended without a SZS status",
                                    report.problem.name
                                );
                                println!("Output/stdout:");
                                println!("{}", report.output.stdout);
                                println!("Output/stderr:");
                                println!("{}", report.output.stderr);
                                println!("Error: {error}");
                                success = false;
                            }
                        },
                        Err(error) => {
                            println!("> Proving <a problem> ended with an error"); // TODO: Get the name of the problem
                            println!("Error: {error}");
                            success = false;
                        }
                    }
                    println!();
                }

                if success {
                    print!("> Success! Anthem found a proof of the theorem.")
                } else {
                    print!("> Failure! Anthem was unable to find a proof of the theorem.")
                }

                if !no_timing {
                    print!(" ({} ms)", start_time.elapsed().as_millis())
                }

                println!()
            }

            Ok(())
        }
    }
}
