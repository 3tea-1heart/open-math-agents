import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156452
-- Sort the interval LCMs for starts 0,...,600. Label each with max(start,300)
-- and coalesce neighboring identical labels. The cut points are a certificate:
-- the proof checks the labels directly and requires no assumption about sorting.
set_option maxHeartbeats 3000000 in
private def recover (x : ℕ) : ℕ :=
  if x < 300043732180920 then
    if x < 83757383837820 then
      if x < 41054869181520 then
        if x < 24115364091000 then
          if x < 15520652161560 then
            if x < 12314819615280 then
              if x < 8579956394520 then
                if x < 8535784340160 then 300 else 314
                else if x < 9374768020800 then 300 else if x < 9410872030560 then 319 else 300
              else if x < 13450852605960 then
                if x < 12430688175360 then 334 else 300
                else if x < 14088971177820 then 339 else if x < 14213325459060 then 304 else 300
            else if x < 19439762728680 then
              if x < 17395835695560 then
                if x < 15724817298960 then 309 else 300
                else if x < 17437408388400 then 354 else if x < 18907665056280 then 300 else 359
              else if x < 20730567768120 then
                if x < 20562747605400 then 300 else 324
                else if x < 22519786784220 then 300 else if x < 22562063203680 then 329 else 300
          else if x < 34540703532720 then
            if x < 29472170527800 then
              if x < 26096449061760 then
                if x < 24526457434080 then 374 else 300
                else if x < 26631355777320 then 379 else if x < 29345812173300 then 300 else 344
              else if x < 32871347031600 then
                if x < 31972227487200 then 300 else 349
                else if x < 33372304907760 then 394 else if x < 33870010260240 then 300 else 302
            else if x < 37335241823880 then
              if x < 36433282785900 then
                if x < 35431587032400 then 303 else 399
                else if x < 36619550287320 then 300 else if x < 37234014275700 then 306 else 300
              else if x < 39724732532520 then
                if x < 39552629702040 then 307 else 310
                else if x < 40315702943880 then 300 else if x < 40585196053080 then 311 else 300
        else if x < 60139158779700 then
          if x < 50472198667800 then
            if x < 44522446930500 then
              if x < 43491853542720 then
                if x < 43260332278020 then 364 else 300
                else if x < 44130193467360 then 315 else if x < 44184040440540 then 414 else 300
              else if x < 47397752098200 then
                if x < 46008476902080 then 369 else 318
                else if x < 48044978261280 then 419 else if x < 49551733038600 then 300 else 322
            else if x < 56422676370060 then
              if x < 53319524772360 then
                if x < 51121711582620 then 323 else 300
                else if x < 54297864676440 then 326 else if x < 55477916829720 then 327 else 300
              else if x < 57323093632560 then
                if x < 56613983385960 then 384 else 300
                else if x < 58362182943120 then 330 else if x < 58434219068280 then 331 else 434
          else if x < 72106852768680 then
            if x < 65122290974160 then
              if x < 61354091280300 then
                if x < 60934331214120 then 300 else 389
                else if x < 62557444109160 then 300 else if x < 62676917743440 then 439 else 335
              else if x < 66420409731120 then
                if x < 66084623672760 then 300 else 338
                else if x < 70867193408760 then 301 else if x < 71830656332820 then 342 else 305
            else if x < 77247771400800 then
              if x < 76125103459080 then
                if x < 75934778119200 then 343 else 346
                else if x < 76311772918920 then 308 else if x < 76409470224360 then 404 else 454
              else if x < 82105099878060 then
                if x < 81300807038880 then 347 else if x < 81558909635280 then 350 else 459
                else if x < 82182009847140 then 409 else if x < 82690564424160 then 312 else 351
      else if x < 168200125362780 then
        if x < 120974992691280 then
          if x < 101728975448100 then
            if x < 95505449211900 then
              if x < 88635296460480 then
                if x < 88449249099960 then 313 else 355
                else if x < 90312936141120 then 316 else if x < 92984270619240 then 317 else 358
              else if x < 98773932045600 then
                if x < 97290597795300 then 320 else 321
                else if x < 99330952440720 then 474 else if x < 100972786365360 then 362 else 363
            else if x < 109079993902320 then
              if x < 105144445966560 then
                if x < 104711837805960 then 424 else 325
                else if x < 106034594757840 then 479 else if x < 107768130366960 then 366 else 367
              else if x < 113111081391000 then
                if x < 110582236597140 then 429 else 328
                else if x < 114940371117000 then 370 else if x < 118833842378160 then 371 else 332
          else if x < 138886587987840 then
            if x < 129863969775540 then
              if x < 126346120362000 then
                if x < 122506049582280 then 333 else 375
                else if x < 127592296834860 then 494 else if x < 128448755771520 then 336 else 378
              else if x < 134159089113000 then
                if x < 133840642017600 then 337 else 444
                else if x < 136744378404480 then 499 else if x < 136882205931240 then 382 else 340
            else if x < 149280870620700 then
              if x < 143067731706900 then
                if x < 139290690493080 then 383 else 341
                else if x < 145481738318280 then 449 else if x < 147737269144920 then 386 else 387
              else if x < 157159259056800 then
                if x < 154679456158920 then 345 else if x < 157053053951640 then 390 else 391
                else if x < 160054057723560 then 348 else if x < 166853293160400 then 514 else 395
        else if x < 223707466717560 then
          if x < 192227928072180 then
            if x < 179879933562840 then
              if x < 171059051006340 then
                if x < 169559685804600 then 352 else 519
                else if x < 173988704127420 then 353 else if x < 174533373159600 then 464 else 398
              else if x < 185229774770040 then
                if x < 182903125723560 then 356 else 357
                else if x < 185456733151800 then 402 else if x < 187987538166120 then 469 else 403
            else if x < 208266594812640 then
              if x < 196466963630520 then
                if x < 195422852084460 then 360 else 361
                else if x < 199363282504680 then 406 else if x < 200944633400280 then 407 else 534
              else if x < 211306983058080 then
                if x < 208648718717040 then 410 else 365
                else if x < 212424349491360 then 411 else if x < 219050438898060 then 539 else 368
          else if x < 252883487925180 then
            if x < 237832111537020 then
              if x < 233588496141000 then
                if x < 223841101804320 then 484 else 415
                else if x < 233643036813480 then 372 else if x < 237345951843000 then 418 else 373
              else if x < 248921866704420 then
                if x < 247266428207400 then 489 else 422
                else if x < 250193347382160 then 376 else if x < 250773753430200 then 554 else 423
            else if x < 269259549229440 then
              if x < 263962300343280 then
                if x < 261545448724560 then 377 else 426
                else if x < 265084982574720 then 559 else if x < 265220560416240 then 380 else 427
              else if x < 284741176168020 then
                if x < 276505100822160 then 381 else if x < 280354359766320 then 430 else 431
                else if x < 286509954034980 then 504 else if x < 296201041484040 then 385 else 435
    else if x < 928725959201040 then
      if x < 519218449669920 then
        if x < 387085338169560 then
          if x < 343675146830400 then
            if x < 323782768261260 then
              if x < 308569864763160 then
                if x < 301993433602560 then 388 else 509
                else if x < 309114438379200 then 438 else if x < 318913854452820 then 574 else 392
              else if x < 325728576586560 then
                if x < 325524089250360 then 393 else 579
                else if x < 330140250310080 then 442 else if x < 338762746719600 then 443 else 396
            else if x < 362438253657480 then
              if x < 348288236049600 then
                if x < 343882586720400 then 446 else 397
                else if x < 359062356298800 then 447 else if x < 359630608378860 then 524 else 400
              else if x < 367260048606360 then
                if x < 365011614988020 then 450 else 401
                else if x < 379171395821400 then 451 else if x < 379973247528420 then 594 else 529
          else if x < 448890912369900 then
            if x < 423925296977520 then
              if x < 398612205822600 then
                if x < 387211588514520 then 455 else 405
                else if x < 402532683038640 then 599 else if x < 404590190965380 then 458 else 408
              else if x < 429418929335760 then
                if x < 428768538438240 then 462 else 412
                else if x < 434997621321120 then 463 else if x < 446257058378040 then 413 else 466
            else if x < 474056378934600 then
              if x < 454139158468380 then
                if x < 451990553774760 then 544 else 467
                else if x < 460673534849220 then 416 else if x < 469560664788600 then 417 else 470
              else if x < 487600152820200 then
                if x < 475542329308200 then 549 else if x < 480748628424600 then 471 else 420
                else if x < 500108013830880 then 421 else if x < 515825746095660 then 475 else 425
        else if x < 695185726074840 then
          if x < 600554405210760 then
            if x < 568496340637260 then
              if x < 545642313650280 then
                if x < 537877211311440 then 478 else 428
                else if x < 552420479037240 then 482 else if x < 556714003081320 then 483 else 564
              else if x < 576373888082580 then
                if x < 573177422997480 then 432 else 486
                else if x < 580239157161720 then 433 else if x < 586799994881100 then 487 else 569
            else if x < 639387942438000 then
              if x < 608800003451640 then
                if x < 601860853685520 then 436 else 490
                else if x < 609215568801840 then 437 else if x < 634105001651940 then 491 else 440
              else if x < 662825598687000 then
                if x < 642732280585980 then 495 else 441
                else if x < 678226174718400 then 498 else if x < 685306680573060 then 445 else 584
          else if x < 784357132606740 then
            if x < 737477296980480 then
              if x < 705905621279100 then
                if x < 703478199944520 then 502 else 503
                else if x < 721054435867920 then 448 else if x < 728851831518720 then 589 else 506
              else if x < 754128249605640 then
                if x < 744270363989880 then 507 else 452
                else if x < 763865743818240 then 453 else if x < 772834813217280 then 510 else 511
            else if x < 838109304119880 then
              if x < 809593825960920 then
                if x < 794655038067660 then 456 else 457
                else if x < 826227215000880 then 515 else if x < 836980714545360 then 460 else 461
              else if x < 887493748587600 then
                if x < 877427656921200 then 518 else if x < 881168598322740 then 522 else 465
                else if x < 915570608928360 then 523 else if x < 918271257971760 then 468 else 526
      else if x < 1678568502691080 then
        if x < 1248299669176560 then
          if x < 1077867193358340 then
            if x < 1012823792716320 then
              if x < 963174717836100 then
                if x < 960687078656760 then 527 else 530
                else if x < 971542299884520 then 472 else if x < 975392578950300 then 531 else 473
              else if x < 1025563714637280 then
                if x < 1015991090369640 then 476 else 535
                else if x < 1050428663998560 then 477 else if x < 1064587515411420 then 538 else 480
            else if x < 1159631912993400 then
              if x < 1109984801496480 then
                if x < 1097853820059360 then 481 else 542
                else if x < 1132374908848680 then 543 else if x < 1147050011586600 then 485 else 546
              else if x < 1198069757671080 then
                if x < 1174746490319220 then 547 else 488
                else if x < 1211115889333560 then 550 else if x < 1233290053915920 then 551 else 492
          else if x < 1436517678727560 then
            if x < 1357689981823560 then
              if x < 1294244947999500 then
                if x < 1264490701634160 then 493 else 555
                else if x < 1305795804353040 then 496 else if x < 1309869635500500 then 558 else 497
              else if x < 1373949742084920 then
                if x < 1362613008559320 then 500 else 562
                else if x < 1377134639201160 then 501 else if x < 1421475608793240 then 563 else 566
            else if x < 1561699901724480 then
              if x < 1482442092331200 then
                if x < 1440621198236220 then 567 else 505
                else if x < 1492375317511680 then 570 else if x < 1498019417294400 then 508 else 571
              else if x < 1610926903213320 then
                if x < 1563782942369340 then 575 else if x < 1582072801344420 then 512 else 513
                else if x < 1638015415316280 then 578 else if x < 1657025265397320 then 516 else 517
        else if x < 2448560384956980 then
          if x < 1914974864610600 then
            if x < 1766433415973520 then
              if x < 1715161437177300 then
                if x < 1695843650231640 then 582 else 583
                else if x < 1734913776185100 then 520 else if x < 1748560565221680 then 521 else 586
              else if x < 1820967982107120 then
                if x < 1815829630425360 then 587 else 525
                else if x < 1839454966697040 then 590 else if x < 1878559326565740 then 591 else 528
            else if x < 2077686107467740 then
              if x < 1973295134609400 then
                if x < 1964999087736360 then 595 else 532
                else if x < 1987119152513880 then 598 else if x < 2054728249926660 then 533 else 536
              else if x < 2171667045518880 then
                if x < 2147846200412640 then 537 else 540
                else if x < 2269164153356100 then 541 else if x < 2344657225541400 then 545 else 548
          else if x < 3155935218068220 then
            if x < 2696438418346260 then
              if x < 2556272569490640 then
                if x < 2475127043744940 then 552 else 553
                else if x < 2583808719251760 then 556 else if x < 2667904678469580 then 557 else 560
              else if x < 2903384322498660 then
                if x < 2813130050968440 then 561 else 565
                else if x < 3027465815371200 then 568 else if x < 3059167028097600 then 572 else 573
            else if x < 3568916493497520 then
              if x < 3288915798288120 then
                if x < 3188752568689380 then 576 else 577
                else if x < 3322880505327240 then 580 else if x < 3461677335202380 then 581 else 585
              else if x < 3868506270119400 then
                if x < 3716196182719020 then 588 else if x < 3753796818631860 then 592 else 593
                else if x < 3907385730120600 then 596 else if x < 4025983278808260 then 597 else 600

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i : Fin 601,
    recover (Finset.lcmInterval i.val 6) = max i.val 300 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m n hm hmax hgap _ he
  have eq := congrArg recover he
  have hm' := table ⟨m, by omega⟩
  have hn' := table ⟨n, by omega⟩
  dsimp only at hm' hn'
  rw [hm', hn'] at eq
  omega
