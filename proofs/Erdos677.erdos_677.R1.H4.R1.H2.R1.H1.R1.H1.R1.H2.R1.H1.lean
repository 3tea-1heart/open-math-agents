import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156451
-- Sort the interval LCMs for starts 0,...,600. Label each with max(start,300)
-- and coalesce neighboring identical labels. The cut points are a certificate:
-- the proof checks the labels directly and requires no assumption about sorting.
set_option maxHeartbeats 3000000 in
private def recover (x : ℕ) : ℕ :=
  if x < 2152318286580 then
    if x < 739078674360 then
      if x < 395599632120 then
        if x < 234736237980 then
          if x < 176891735580 then
            if x < 144227200320 then
              if x < 119439709740 then
                if x < 119281922760 then 300 else 307
                else if x < 127178873640 then 300 else if x < 129957167760 then 311 else 300
              else if x < 153410938200 then
                if x < 147110270580 then 319 else 300
                else if x < 153951360420 then 323 else if x < 173181551760 then 300 else 331
            else if x < 216353126160 then
              if x < 186845003520 then
                if x < 183803277840 then 300 else 335
                else if x < 206609893320 then 300 else if x < 209698873560 then 343 else 300
              else if x < 218832213600 then
                if x < 217794644760 then 301 else 300
                else if x < 219189707580 then 347 else if x < 230966740620 then 300 else 305
          else if x < 291979827720 then
            if x < 262562331780 then
              if x < 251851940340 then
                if x < 245011770360 then 300 else 355
                else if x < 259009110360 then 300 else if x < 262109948100 then 359 else 300
              else if x < 279606613440 then
                if x < 271781126100 then 313 else 300
                else if x < 288296719200 then 317 else if x < 288922601520 then 300 else 367
            else if x < 335978868960 then
              if x < 316349963160 then
                if x < 304881621000 then 300 else 371
                else if x < 320574140040 then 325 else if x < 335346636240 then 300 else 303
              else if x < 357034930560 then
                if x < 336116220660 then 300 else if x < 338914922880 then 329 else 379
                else if x < 359883186180 then 383 else if x < 378612156780 then 300 else 337
        else if x < 539060501760 then
          if x < 459627232680 then
            if x < 416093000400 then
              if x < 401414093640 then
                if x < 398272574700 then 391 else 300
                else if x < 406465920960 then 341 else if x < 411772424700 then 315 else 300
              else if x < 439870263120 then
                if x < 423608432940 then 395 else 300
                else if x < 450313063200 then 302 else if x < 454482941220 then 349 else 304
            else if x < 489169952040 then
              if x < 478554843000 then
                if x < 476487607260 then 403 else 353
                else if x < 482719812360 then 300 else if x < 484873270440 then 407 else 308
              else if x < 531689077920 then
                if x < 495309054240 then 327 else if x < 500666198760 then 300 else 310
                else if x < 532487335380 then 415 else if x < 533486521260 then 361 else 314
          else if x < 641543157360 then
            if x < 585923001300 then
              if x < 557620612920 then
                if x < 550529791680 then 300 else 316
                else if x < 562395468240 then 419 else if x < 584819678520 then 365 else 339
              else if x < 605536970220 then
                if x < 604289427300 then 320 else 322
                else if x < 612518615280 then 300 else if x < 626242617000 then 427 else 373
            else if x < 694878692640 then
              if x < 660270203460 then
                if x < 642403912920 then 431 else 326
                else if x < 662169081420 then 377 else if x < 678415638180 then 328 else 300
              else if x < 724401153840 then
                if x < 702892630440 then 351 else if x < 703158830640 then 439 else 332
                else if x < 732762030780 then 334 else if x < 735278953920 then 385 else 443
      else if x < 1303255846620 then
        if x < 989218070820 then
          if x < 853306666800 then
            if x < 803632491480 then
              if x < 768425856660 then
                if x < 758148190800 then 309 else 300
                else if x < 771320648280 then 338 else if x < 791226623880 then 389 else 340
              else if x < 838451776380 then
                if x < 820916962320 then 451 else 363
                else if x < 839664507960 then 344 else if x < 845207075160 then 455 else 300
            else if x < 915605393040 then
              if x < 892574291700 then
                if x < 862895205900 then 397 else 346
                else if x < 896834434860 then 321 else if x < 913492213920 then 401 else 350
              else if x < 940085966820 then
                if x < 939665504820 then 463 else 352
                else if x < 955582566120 then 300 else if x < 964614563640 then 467 else 375
          else if x < 1127765413320 then
            if x < 1043300236380 then
              if x < 1021805171640 then
                if x < 993811787640 then 409 else 356
                else if x < 1038180480480 then 358 else if x < 1039725600480 then 413 else 475
              else if x < 1079684265660 then
                if x < 1070575156560 then 300 else 333
                else if x < 1083963360480 then 362 else if x < 1109591058960 then 479 else 364
            else if x < 1196811475860 then
              if x < 1155387416040 then
                if x < 1141920732600 then 387 else 421
                else if x < 1171392721380 then 300 else if x < 1176955694040 then 368 else 487
              else if x < 1269229689000 then
                if x < 1203309376500 then 425 else if x < 1225785852720 then 370 else 491
                else if x < 1275904877100 then 374 else if x < 1276907666160 then 345 else 300
        else if x < 1704017663040 then
          if x < 1494844899840 then
            if x < 1374266373480 then
              if x < 1312924574220 then
                if x < 1312281001200 then 376 else 399
                else if x < 1328307813000 then 433 else if x < 1373497319040 then 499 else 380
              else if x < 1408444241820 then
                if x < 1382078978280 then 437 else 503
                else if x < 1409735859840 then 306 else if x < 1484507533860 then 382 else 386
            else if x < 1550603959380 then
              if x < 1511596080360 then
                if x < 1503827438400 then 511 else 445
                else if x < 1520194122720 then 357 else if x < 1523064630360 then 411 else 388
              else if x < 1602582183180 then
                if x < 1553922890520 then 312 else if x < 1572172875900 then 515 else 449
                else if x < 1643567351580 then 392 else if x < 1677681944400 then 394 else 523
          else if x < 1877987228040 then
            if x < 1771579351620 then
              if x < 1728053199600 then
                if x < 1716317576820 then 318 else 457
                else if x < 1742450204880 then 398 else if x < 1753662611400 then 527 else 423
              else if x < 1792249924080 then
                if x < 1780897877220 then 400 else 369
                else if x < 1861262754120 then 461 else if x < 1869340691400 then 404 else 324
            else if x < 2014973071320 then
              if x < 1948847243040 then
                if x < 1907446248840 then 535 else 406
                else if x < 1952176138440 then 539 else if x < 2002563411660 then 469 else 410
              else if x < 2051524107360 then
                if x < 2036310185700 then 435 else if x < 2047253344020 then 473 else 330
                else if x < 2087283327360 then 412 else if x < 2096983567800 then 381 else 547
    else if x < 5660784506520 then
      if x < 3322150879320 then
        if x < 2663716255200 then
          if x < 2420271773640 then
            if x < 2306262543480 then
              if x < 2204179592580 then
                if x < 2174355277080 then 416 else 551
                else if x < 2213279657820 then 418 else if x < 2238461347980 then 481 else 336
              else if x < 2310901198200 then
                if x < 2306544609600 then 485 else 447
                else if x < 2335949560560 then 422 else if x < 2365790126700 then 559 else 424
            else if x < 2536744044240 then
              if x < 2443696324440 then
                if x < 2434456904220 then 563 else 393
                else if x < 2478696826320 then 342 else if x < 2501602543440 then 428 else 493
              else if x < 2604114583500 then
                if x < 2596220827200 then 430 else 571
                else if x < 2630932568880 then 497 else if x < 2656100866740 then 459 else 434
          else if x < 2978808458640 then
            if x < 2843520186780 then
              if x < 2717440747560 then
                if x < 2687951638080 then 348 else 575
                else if x < 2819219566020 then 436 else if x < 2826361959960 then 505 else 405
              else if x < 2899305949260 then
                if x < 2879191256760 then 440 else 583
                else if x < 2908290862380 then 354 else if x < 2931975083520 then 442 else 509
            else if x < 3168308346840 then
              if x < 3041372980800 then
                if x < 2990832259800 then 587 else 471
                else if x < 3109716393300 then 446 else if x < 3151277509380 then 448 else 360
              else if x < 3267188190420 then
                if x < 3186314250600 then 517 else if x < 3250088925720 then 595 else 452
                else if x < 3292056501300 then 417 else if x < 3294315750600 then 521 else 599
        else if x < 4340205874620 then
          if x < 3781839477780 then
            if x < 3551151846060 then
              if x < 3420470798640 then
                if x < 3389082693480 then 454 else 483
                else if x < 3470109336540 then 366 else if x < 3546039549360 then 458 else 460
              else if x < 3701887321860 then
                if x < 3686677462920 then 529 else 533
                else if x < 3707753907000 then 464 else if x < 3761379100080 then 372 else 429
            else if x < 4030019739900 then
              if x < 3945887939400 then
                if x < 3828670314000 then 466 else 495
                else if x < 3970140851040 then 470 else if x < 4014023617860 then 541 else 378
              else if x < 4291061567520 then
                if x < 4118265251100 then 472 else if x < 4202588351520 then 545 else 476
                else if x < 4312732730880 then 478 else if x < 4313639467020 then 507 else 441
          else if x < 4928942807880 then
            if x < 4687256247240 then
              if x < 4472477980740 then
                if x < 4427776464660 then 384 else 553
                else if x < 4565458504440 then 482 else if x < 4589358293520 then 484 else 557
              else if x < 4844562451560 then
                if x < 4756058665260 then 390 else 488
                else if x < 4853716561980 then 519 else if x < 4926672593640 then 490 else 565
            else if x < 5366363564520 then
              if x < 5056160398800 then
                if x < 5053844814480 then 453 else 494
                else if x < 5102608651140 then 396 else if x < 5156354374500 then 569 else 496
              else if x < 5469558436860 then
                if x < 5427610613880 then 500 else if x < 5447934552060 then 531 else 402
                else if x < 5473903354920 then 577 else if x < 5612538842820 then 502 else 465
      else if x < 10186456267620 then
        if x < 7521034967160 then
          if x < 6369960960480 then
            if x < 6059280973680 then
              if x < 5806907850240 then
                if x < 5694154933740 then 581 else 506
                else if x < 5863625956020 then 508 else if x < 6037771978260 then 408 else 512
              else if x < 6155925297060 then
                if x < 6065490718560 then 589 else 543
                else if x < 6266772652140 then 514 else if x < 6304313352480 then 593 else 414
            else if x < 6774761439600 then
              if x < 6521526377100 then
                if x < 6397780947480 then 477 else 518
                else if x < 6761982361680 then 520 else if x < 6771107442600 then 555 else 420
              else if x < 7207033682940 then
                if x < 6904295172720 then 524 else if x < 7169306557140 then 526 else 530
                else if x < 7265151353460 then 489 else if x < 7304829322440 then 426 else 532
          else if x < 8619206889720 then
            if x < 8129880130680 then
              if x < 7723740176460 then
                if x < 7582023062460 then 567 else 536
                else if x < 7787621104620 then 538 else if x < 8013531533280 then 432 else 542
              else if x < 8339726074680 then
                if x < 8161652952180 then 501 else 544
                else if x < 8346771519240 then 438 else if x < 8464466518200 then 579 else 548
            else if x < 9243492294960 then
              if x < 8935476692220 then
                if x < 8922709467840 then 550 else 444
                else if x < 9097055407440 then 554 else if x < 9144929487540 then 556 else 513
              else if x < 9595866257460 then
                if x < 9427225012260 then 591 else if x < 9537848780460 then 560 else 450
                else if x < 9940388872680 then 562 else if x < 10116321681180 then 566 else 568
        else if x < 15781561873500 then
          if x < 11814598413660 then
            if x < 11033745912420 then
              if x < 10475660260800 then
                if x < 10258924465680 then 456 else 525
                else if x < 10659118564800 then 572 else if x < 10869879409680 then 574 else 462
              else if x < 11478928770540 then
                if x < 11224968594840 then 578 else 580
                else if x < 11589501378840 then 537 else if x < 11615367467340 then 468 else 584
            else if x < 12852180299400 then
              if x < 12346741505700 then
                if x < 12221261624880 then 586 else 590
                else if x < 12428749774980 then 474 else if x < 12812334565800 then 592 else 549
              else if x < 13979937146280 then
                if x < 13068179699400 then 596 else if x < 13143055745820 then 598 else 480
                else if x < 14266869938340 then 486 else if x < 14858916312240 then 561 else 492
          else if x < 23602705499040 then
            if x < 18827763394440 then
              if x < 16749480951060 then
                if x < 15850606363200 then 498 else 573
                else if x < 17571966168540 then 504 else if x < 17764319623680 then 585 else 510
              else if x < 19941537657300 then
                if x < 19439730000600 then 516 else 597
                else if x < 21107408163660 then 522 else if x < 22327181488920 then 528 else 534
            else if x < 30884210256900 then
              if x < 26328606289860 then
                if x < 24935869817100 then 540 else 546
                else if x < 27782889454320 then 552 else if x < 29300737004280 then 558 else 564
              else if x < 36049661550480 then
                if x < 32535414619260 then 570 else if x < 34256500054920 then 576 else 582
                else if x < 37917139582140 then 588 else if x < 39861220582260 then 594 else 600

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i : Fin 601,
    recover (Finset.lcmInterval i.val 5) = max i.val 300 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m n hm hmax hgap _ he
  have eq := congrArg recover he
  have hm' := table ⟨m, by omega⟩
  have hn' := table ⟨n, by omega⟩
  dsimp only at hm' hn'
  rw [hm', hn'] at eq
  omega
