import OMAReductions.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 2500 (cases in [2351, 2500]). -/

namespace OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2351 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2351*(2351+1) ∧ 2351*(2351+1) < q ∧ q-p < 2351 :=
  ⟨5527237, 5529571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2352 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2352*(2352+1) ∧ 2352*(2352+1) < q ∧ q-p < 2352 :=
  ⟨5531927, 5534261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2353 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2353*(2353+1) ∧ 2353*(2353+1) < q ∧ q-p < 2353 :=
  ⟨5536639, 5538989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2354 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2354*(2354+1) ∧ 2354*(2354+1) < q ∧ q-p < 2354 :=
  ⟨5541353, 5543701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2355 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2355*(2355+1) ∧ 2355*(2355+1) < q ∧ q-p < 2355 :=
  ⟨5546069, 5548421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2356 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2356*(2356+1) ∧ 2356*(2356+1) < q ∧ q-p < 2356 :=
  ⟨5550763, 5553103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2357 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2357*(2357+1) ∧ 2357*(2357+1) < q ∧ q-p < 2357 :=
  ⟨5555461, 5557813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2358 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2358*(2358+1) ∧ 2358*(2358+1) < q ∧ q-p < 2358 :=
  ⟨5560213, 5562551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2359 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2359*(2359+1) ∧ 2359*(2359+1) < q ∧ q-p < 2359 :=
  ⟨5564927, 5567249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2360 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2360*(2360+1) ∧ 2360*(2360+1) < q ∧ q-p < 2360 :=
  ⟨5569609, 5571961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2361 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2361*(2361+1) ∧ 2361*(2361+1) < q ∧ q-p < 2361 :=
  ⟨5574343, 5576693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2362 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2362*(2362+1) ∧ 2362*(2362+1) < q ∧ q-p < 2362 :=
  ⟨5579089, 5581447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2363 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2363*(2363+1) ∧ 2363*(2363+1) < q ∧ q-p < 2363 :=
  ⟨5583791, 5586151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2364 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2364*(2364+1) ∧ 2364*(2364+1) < q ∧ q-p < 2364 :=
  ⟨5588501, 5590861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2365 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2365*(2365+1) ∧ 2365*(2365+1) < q ∧ q-p < 2365 :=
  ⟨5593241, 5595599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2366 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2366*(2366+1) ∧ 2366*(2366+1) < q ∧ q-p < 2366 :=
  ⟨5597971, 5600333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2367 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2367*(2367+1) ∧ 2367*(2367+1) < q ∧ q-p < 2367 :=
  ⟨5602747, 5605099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2368 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2368*(2368+1) ∧ 2368*(2368+1) < q ∧ q-p < 2368 :=
  ⟨5607439, 5609797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2369 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2369*(2369+1) ∧ 2369*(2369+1) < q ∧ q-p < 2369 :=
  ⟨5612179, 5614547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2370 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2370*(2370+1) ∧ 2370*(2370+1) < q ∧ q-p < 2370 :=
  ⟨5616917, 5619281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2371 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2371*(2371+1) ∧ 2371*(2371+1) < q ∧ q-p < 2371 :=
  ⟨5621653, 5624023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2372 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2372*(2372+1) ∧ 2372*(2372+1) < q ∧ q-p < 2372 :=
  ⟨5626391, 5628757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2373 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2373*(2373+1) ∧ 2373*(2373+1) < q ∧ q-p < 2373 :=
  ⟨5631169, 5633503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2374 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2374*(2374+1) ∧ 2374*(2374+1) < q ∧ q-p < 2374 :=
  ⟨5635921, 5638253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2375 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2375*(2375+1) ∧ 2375*(2375+1) < q ∧ q-p < 2375 :=
  ⟨5640671, 5643041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2376 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2376*(2376+1) ∧ 2376*(2376+1) < q ∧ q-p < 2376 :=
  ⟨5645407, 5647771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2377 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2377*(2377+1) ∧ 2377*(2377+1) < q ∧ q-p < 2377 :=
  ⟨5650187, 5652511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2378 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2378*(2378+1) ∧ 2378*(2378+1) < q ∧ q-p < 2378 :=
  ⟨5654921, 5657297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2379 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2379*(2379+1) ∧ 2379*(2379+1) < q ∧ q-p < 2379 :=
  ⟨5659673, 5662039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2380 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2380*(2380+1) ∧ 2380*(2380+1) < q ∧ q-p < 2380 :=
  ⟨5664419, 5666783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2381 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2381*(2381+1) ∧ 2381*(2381+1) < q ∧ q-p < 2381 :=
  ⟨5669189, 5671553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2382 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2382*(2382+1) ∧ 2382*(2382+1) < q ∧ q-p < 2382 :=
  ⟨5673947, 5676313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2383 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2383*(2383+1) ∧ 2383*(2383+1) < q ∧ q-p < 2383 :=
  ⟨5678713, 5681089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2384 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2384*(2384+1) ∧ 2384*(2384+1) < q ∧ q-p < 2384 :=
  ⟨5683481, 5685857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2385 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2385*(2385+1) ∧ 2385*(2385+1) < q ∧ q-p < 2385 :=
  ⟨5688247, 5690611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2386 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2386*(2386+1) ∧ 2386*(2386+1) < q ∧ q-p < 2386 :=
  ⟨5693021, 5695399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2387 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2387*(2387+1) ∧ 2387*(2387+1) < q ∧ q-p < 2387 :=
  ⟨5697793, 5700157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2388 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2388*(2388+1) ∧ 2388*(2388+1) < q ∧ q-p < 2388 :=
  ⟨5702563, 5704949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2389 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2389*(2389+1) ∧ 2389*(2389+1) < q ∧ q-p < 2389 :=
  ⟨5707357, 5709719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2390 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2390*(2390+1) ∧ 2390*(2390+1) < q ∧ q-p < 2390 :=
  ⟨5712121, 5714491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2391 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2391*(2391+1) ∧ 2391*(2391+1) < q ∧ q-p < 2391 :=
  ⟨5716897, 5719277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2392 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2392*(2392+1) ∧ 2392*(2392+1) < q ∧ q-p < 2392 :=
  ⟨5721713, 5724097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2393 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2393*(2393+1) ∧ 2393*(2393+1) < q ∧ q-p < 2393 :=
  ⟨5726477, 5728859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2394 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2394*(2394+1) ∧ 2394*(2394+1) < q ∧ q-p < 2394 :=
  ⟨5731259, 5733643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2395 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2395*(2395+1) ∧ 2395*(2395+1) < q ∧ q-p < 2395 :=
  ⟨5736067, 5738449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2396 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2396*(2396+1) ∧ 2396*(2396+1) < q ∧ q-p < 2396 :=
  ⟨5740829, 5743219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2397 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2397*(2397+1) ∧ 2397*(2397+1) < q ∧ q-p < 2397 :=
  ⟨5745629, 5748007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2398 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2398*(2398+1) ∧ 2398*(2398+1) < q ∧ q-p < 2398 :=
  ⟨5750441, 5752823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2399 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2399*(2399+1) ∧ 2399*(2399+1) < q ∧ q-p < 2399 :=
  ⟨5755219, 5757617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2400 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2400*(2400+1) ∧ 2400*(2400+1) < q ∧ q-p < 2400 :=
  ⟨5760071, 5762411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2401 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2401*(2401+1) ∧ 2401*(2401+1) < q ∧ q-p < 2401 :=
  ⟨5764817, 5767207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2402 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2402*(2402+1) ∧ 2402*(2402+1) < q ∧ q-p < 2402 :=
  ⟨5769649, 5772007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2403 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2403*(2403+1) ∧ 2403*(2403+1) < q ∧ q-p < 2403 :=
  ⟨5774429, 5776831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2404 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2404*(2404+1) ∧ 2404*(2404+1) < q ∧ q-p < 2404 :=
  ⟨5779231, 5781623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2405 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2405*(2405+1) ∧ 2405*(2405+1) < q ∧ q-p < 2405 :=
  ⟨5784047, 5786441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2406 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2406*(2406+1) ∧ 2406*(2406+1) < q ∧ q-p < 2406 :=
  ⟨5788873, 5791249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2407 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2407*(2407+1) ∧ 2407*(2407+1) < q ∧ q-p < 2407 :=
  ⟨5793661, 5796061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2408 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2408*(2408+1) ∧ 2408*(2408+1) < q ∧ q-p < 2408 :=
  ⟨5798483, 5800889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2409 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2409*(2409+1) ∧ 2409*(2409+1) < q ∧ q-p < 2409 :=
  ⟨5803283, 5805691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2410 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2410*(2410+1) ∧ 2410*(2410+1) < q ∧ q-p < 2410 :=
  ⟨5808113, 5810521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2411 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2411*(2411+1) ∧ 2411*(2411+1) < q ∧ q-p < 2411 :=
  ⟨5812927, 5815333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2412 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2412*(2412+1) ∧ 2412*(2412+1) < q ∧ q-p < 2412 :=
  ⟨5817803, 5820187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2413 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2413*(2413+1) ∧ 2413*(2413+1) < q ∧ q-p < 2413 :=
  ⟨5822599, 5825009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2414 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2414*(2414+1) ∧ 2414*(2414+1) < q ∧ q-p < 2414 :=
  ⟨5827417, 5829823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2415 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2415*(2415+1) ∧ 2415*(2415+1) < q ∧ q-p < 2415 :=
  ⟨5832257, 5834657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2416 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2416*(2416+1) ∧ 2416*(2416+1) < q ∧ q-p < 2416 :=
  ⟨5837081, 5839481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2417 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2417*(2417+1) ∧ 2417*(2417+1) < q ∧ q-p < 2417 :=
  ⟨5841907, 5844313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2418 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2418*(2418+1) ∧ 2418*(2418+1) < q ∧ q-p < 2418 :=
  ⟨5846747, 5849149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2419 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2419*(2419+1) ∧ 2419*(2419+1) < q ∧ q-p < 2419 :=
  ⟨5851589, 5853989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2420 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2420*(2420+1) ∧ 2420*(2420+1) < q ∧ q-p < 2420 :=
  ⟨5856419, 5858833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2421 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2421*(2421+1) ∧ 2421*(2421+1) < q ∧ q-p < 2421 :=
  ⟨5861249, 5863667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2422 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2422*(2422+1) ∧ 2422*(2422+1) < q ∧ q-p < 2422 :=
  ⟨5866097, 5868509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2423 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2423*(2423+1) ∧ 2423*(2423+1) < q ∧ q-p < 2423 :=
  ⟨5870939, 5873359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2424 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2424*(2424+1) ∧ 2424*(2424+1) < q ∧ q-p < 2424 :=
  ⟨5875811, 5878219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2425 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2425*(2425+1) ∧ 2425*(2425+1) < q ∧ q-p < 2425 :=
  ⟨5880653, 5883077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2426 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2426*(2426+1) ∧ 2426*(2426+1) < q ∧ q-p < 2426 :=
  ⟨5885501, 5887909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2427 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2427*(2427+1) ∧ 2427*(2427+1) < q ∧ q-p < 2427 :=
  ⟨5890349, 5892767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2428 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2428*(2428+1) ∧ 2428*(2428+1) < q ∧ q-p < 2428 :=
  ⟨5895203, 5897621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2429 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2429*(2429+1) ∧ 2429*(2429+1) < q ∧ q-p < 2429 :=
  ⟨5900047, 5902471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2430 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2430*(2430+1) ∧ 2430*(2430+1) < q ∧ q-p < 2430 :=
  ⟨5904907, 5907331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2431 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2431*(2431+1) ∧ 2431*(2431+1) < q ∧ q-p < 2431 :=
  ⟨5909819, 5912239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2432 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2432*(2432+1) ∧ 2432*(2432+1) < q ∧ q-p < 2432 :=
  ⟨5914717, 5917099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2433 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2433*(2433+1) ∧ 2433*(2433+1) < q ∧ q-p < 2433 :=
  ⟨5919547, 5921957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2434 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2434*(2434+1) ∧ 2434*(2434+1) < q ∧ q-p < 2434 :=
  ⟨5924383, 5926793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2435 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2435*(2435+1) ∧ 2435*(2435+1) < q ∧ q-p < 2435 :=
  ⟨5929283, 5931661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2436 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2436*(2436+1) ∧ 2436*(2436+1) < q ∧ q-p < 2436 :=
  ⟨5934133, 5936563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2437 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2437*(2437+1) ∧ 2437*(2437+1) < q ∧ q-p < 2437 :=
  ⟨5939023, 5941447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2438 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2438*(2438+1) ∧ 2438*(2438+1) < q ∧ q-p < 2438 :=
  ⟨5943853, 5946289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2439 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2439*(2439+1) ∧ 2439*(2439+1) < q ∧ q-p < 2439 :=
  ⟨5948753, 5951189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2440 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2440*(2440+1) ∧ 2440*(2440+1) < q ∧ q-p < 2440 :=
  ⟨5953637, 5956073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2441 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2441*(2441+1) ∧ 2441*(2441+1) < q ∧ q-p < 2441 :=
  ⟨5958521, 5960951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2442 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2442*(2442+1) ∧ 2442*(2442+1) < q ∧ q-p < 2442 :=
  ⟨5963381, 5965807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2443 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2443*(2443+1) ∧ 2443*(2443+1) < q ∧ q-p < 2443 :=
  ⟨5968267, 5970697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2444 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2444*(2444+1) ∧ 2444*(2444+1) < q ∧ q-p < 2444 :=
  ⟨5973161, 5975597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2445 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2445*(2445+1) ∧ 2445*(2445+1) < q ∧ q-p < 2445 :=
  ⟨5978047, 5980477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2446 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2446*(2446+1) ∧ 2446*(2446+1) < q ∧ q-p < 2446 :=
  ⟨5982947, 5985389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2447 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2447*(2447+1) ∧ 2447*(2447+1) < q ∧ q-p < 2447 :=
  ⟨5987873, 5990293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2448 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2448*(2448+1) ∧ 2448*(2448+1) < q ∧ q-p < 2448 :=
  ⟨5992717, 5995163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2449 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2449*(2449+1) ∧ 2449*(2449+1) < q ∧ q-p < 2449 :=
  ⟨5997611, 6000053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2450 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2450*(2450+1) ∧ 2450*(2450+1) < q ∧ q-p < 2450 :=
  ⟨6002509, 6004951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2451 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2451*(2451+1) ∧ 2451*(2451+1) < q ∧ q-p < 2451 :=
  ⟨6007403, 6009853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2452 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2452*(2452+1) ∧ 2452*(2452+1) < q ∧ q-p < 2452 :=
  ⟨6012329, 6014777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2453 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2453*(2453+1) ∧ 2453*(2453+1) < q ∧ q-p < 2453 :=
  ⟨6017257, 6019667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2454 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2454*(2454+1) ∧ 2454*(2454+1) < q ∧ q-p < 2454 :=
  ⟨6022147, 6024583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2455 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2455*(2455+1) ∧ 2455*(2455+1) < q ∧ q-p < 2455 :=
  ⟨6027053, 6029497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2456 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2456*(2456+1) ∧ 2456*(2456+1) < q ∧ q-p < 2456 :=
  ⟨6031979, 6034393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2457 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2457*(2457+1) ∧ 2457*(2457+1) < q ∧ q-p < 2457 :=
  ⟨6036907, 6039343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2458 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2458*(2458+1) ∧ 2458*(2458+1) < q ∧ q-p < 2458 :=
  ⟨6041809, 6044237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2459 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2459*(2459+1) ∧ 2459*(2459+1) < q ∧ q-p < 2459 :=
  ⟨6046697, 6049151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2460 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2460*(2460+1) ∧ 2460*(2460+1) < q ∧ q-p < 2460 :=
  ⟨6051623, 6054071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2461 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2461*(2461+1) ∧ 2461*(2461+1) < q ∧ q-p < 2461 :=
  ⟨6056543, 6058991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2462 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2462*(2462+1) ∧ 2462*(2462+1) < q ∧ q-p < 2462 :=
  ⟨6061459, 6063913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2463 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2463*(2463+1) ∧ 2463*(2463+1) < q ∧ q-p < 2463 :=
  ⟨6066383, 6068833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2464 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2464*(2464+1) ∧ 2464*(2464+1) < q ∧ q-p < 2464 :=
  ⟨6071369, 6073813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2465 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2465*(2465+1) ∧ 2465*(2465+1) < q ∧ q-p < 2465 :=
  ⟨6076229, 6078691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2466 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2466*(2466+1) ∧ 2466*(2466+1) < q ∧ q-p < 2466 :=
  ⟨6081181, 6083641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2467 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2467*(2467+1) ∧ 2467*(2467+1) < q ∧ q-p < 2467 :=
  ⟨6086117, 6088559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2468 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2468*(2468+1) ∧ 2468*(2468+1) < q ∧ q-p < 2468 :=
  ⟨6091103, 6093499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2469 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2469*(2469+1) ∧ 2469*(2469+1) < q ∧ q-p < 2469 :=
  ⟨6095987, 6098447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2470 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2470*(2470+1) ∧ 2470*(2470+1) < q ∧ q-p < 2470 :=
  ⟨6100931, 6103381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2471 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2471*(2471+1) ∧ 2471*(2471+1) < q ∧ q-p < 2471 :=
  ⟨6105877, 6108313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2472 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2472*(2472+1) ∧ 2472*(2472+1) < q ∧ q-p < 2472 :=
  ⟨6110827, 6113273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2473 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2473*(2473+1) ∧ 2473*(2473+1) < q ∧ q-p < 2473 :=
  ⟨6115783, 6118219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2474 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2474*(2474+1) ∧ 2474*(2474+1) < q ∧ q-p < 2474 :=
  ⟨6120703, 6123163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2475 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2475*(2475+1) ∧ 2475*(2475+1) < q ∧ q-p < 2475 :=
  ⟨6125653, 6128107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2476 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2476*(2476+1) ∧ 2476*(2476+1) < q ∧ q-p < 2476 :=
  ⟨6130603, 6133069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2477 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2477*(2477+1) ∧ 2477*(2477+1) < q ∧ q-p < 2477 :=
  ⟨6135553, 6138019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2478 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2478*(2478+1) ∧ 2478*(2478+1) < q ∧ q-p < 2478 :=
  ⟨6140521, 6142963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2479 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2479*(2479+1) ∧ 2479*(2479+1) < q ∧ q-p < 2479 :=
  ⟨6145481, 6147937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2480 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2480*(2480+1) ∧ 2480*(2480+1) < q ∧ q-p < 2480 :=
  ⟨6150421, 6152893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2481 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2481*(2481+1) ∧ 2481*(2481+1) < q ∧ q-p < 2481 :=
  ⟨6155417, 6157847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2482 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2482*(2482+1) ∧ 2482*(2482+1) < q ∧ q-p < 2482 :=
  ⟨6160331, 6162809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2483 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2483*(2483+1) ∧ 2483*(2483+1) < q ∧ q-p < 2483 :=
  ⟨6165307, 6167773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2484 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2484*(2484+1) ∧ 2484*(2484+1) < q ∧ q-p < 2484 :=
  ⟨6170317, 6172741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2485 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2485*(2485+1) ∧ 2485*(2485+1) < q ∧ q-p < 2485 :=
  ⟨6175259, 6177739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2486 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2486*(2486+1) ∧ 2486*(2486+1) < q ∧ q-p < 2486 :=
  ⟨6180233, 6182717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2487 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2487*(2487+1) ∧ 2487*(2487+1) < q ∧ q-p < 2487 :=
  ⟨6185177, 6187661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2488 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2488*(2488+1) ∧ 2488*(2488+1) < q ∧ q-p < 2488 :=
  ⟨6190187, 6192671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2489 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2489*(2489+1) ∧ 2489*(2489+1) < q ∧ q-p < 2489 :=
  ⟨6195143, 6197617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2490 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2490*(2490+1) ∧ 2490*(2490+1) < q ∧ q-p < 2490 :=
  ⟨6200141, 6202601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2491 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2491*(2491+1) ∧ 2491*(2491+1) < q ∧ q-p < 2491 :=
  ⟨6205091, 6207577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2492 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2492*(2492+1) ∧ 2492*(2492+1) < q ∧ q-p < 2492 :=
  ⟨6210097, 6212561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2493 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2493*(2493+1) ∧ 2493*(2493+1) < q ∧ q-p < 2493 :=
  ⟨6215051, 6217543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2494 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2494*(2494+1) ∧ 2494*(2494+1) < q ∧ q-p < 2494 :=
  ⟨6220043, 6222533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2495 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2495*(2495+1) ∧ 2495*(2495+1) < q ∧ q-p < 2495 :=
  ⟨6225029, 6227521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2496 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2496*(2496+1) ∧ 2496*(2496+1) < q ∧ q-p < 2496 :=
  ⟨6230047, 6232531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2497 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2497*(2497+1) ∧ 2497*(2497+1) < q ∧ q-p < 2497 :=
  ⟨6235013, 6237509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2498 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2498*(2498+1) ∧ 2498*(2498+1) < q ∧ q-p < 2498 :=
  ⟨6240007, 6242503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2499 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2499*(2499+1) ∧ 2499*(2499+1) < q ∧ q-p < 2499 :=
  ⟨6245023, 6247519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2500 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2500*(2500+1) ∧ 2500*(2500+1) < q ∧ q-p < 2500 :=
  ⟨6250009, 6252503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2351_2375 (k : ℕ) (hlo : 2351 ≤ k) (hhi : k ≤ 2375) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2351
  · exact exists_2352
  · exact exists_2353
  · exact exists_2354
  · exact exists_2355
  · exact exists_2356
  · exact exists_2357
  · exact exists_2358
  · exact exists_2359
  · exact exists_2360
  · exact exists_2361
  · exact exists_2362
  · exact exists_2363
  · exact exists_2364
  · exact exists_2365
  · exact exists_2366
  · exact exists_2367
  · exact exists_2368
  · exact exists_2369
  · exact exists_2370
  · exact exists_2371
  · exact exists_2372
  · exact exists_2373
  · exact exists_2374
  · exact exists_2375
private theorem block_2376_2400 (k : ℕ) (hlo : 2376 ≤ k) (hhi : k ≤ 2400) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2376
  · exact exists_2377
  · exact exists_2378
  · exact exists_2379
  · exact exists_2380
  · exact exists_2381
  · exact exists_2382
  · exact exists_2383
  · exact exists_2384
  · exact exists_2385
  · exact exists_2386
  · exact exists_2387
  · exact exists_2388
  · exact exists_2389
  · exact exists_2390
  · exact exists_2391
  · exact exists_2392
  · exact exists_2393
  · exact exists_2394
  · exact exists_2395
  · exact exists_2396
  · exact exists_2397
  · exact exists_2398
  · exact exists_2399
  · exact exists_2400
private theorem block_2401_2425 (k : ℕ) (hlo : 2401 ≤ k) (hhi : k ≤ 2425) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2401
  · exact exists_2402
  · exact exists_2403
  · exact exists_2404
  · exact exists_2405
  · exact exists_2406
  · exact exists_2407
  · exact exists_2408
  · exact exists_2409
  · exact exists_2410
  · exact exists_2411
  · exact exists_2412
  · exact exists_2413
  · exact exists_2414
  · exact exists_2415
  · exact exists_2416
  · exact exists_2417
  · exact exists_2418
  · exact exists_2419
  · exact exists_2420
  · exact exists_2421
  · exact exists_2422
  · exact exists_2423
  · exact exists_2424
  · exact exists_2425
private theorem block_2426_2450 (k : ℕ) (hlo : 2426 ≤ k) (hhi : k ≤ 2450) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2426
  · exact exists_2427
  · exact exists_2428
  · exact exists_2429
  · exact exists_2430
  · exact exists_2431
  · exact exists_2432
  · exact exists_2433
  · exact exists_2434
  · exact exists_2435
  · exact exists_2436
  · exact exists_2437
  · exact exists_2438
  · exact exists_2439
  · exact exists_2440
  · exact exists_2441
  · exact exists_2442
  · exact exists_2443
  · exact exists_2444
  · exact exists_2445
  · exact exists_2446
  · exact exists_2447
  · exact exists_2448
  · exact exists_2449
  · exact exists_2450
private theorem block_2451_2475 (k : ℕ) (hlo : 2451 ≤ k) (hhi : k ≤ 2475) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2451
  · exact exists_2452
  · exact exists_2453
  · exact exists_2454
  · exact exists_2455
  · exact exists_2456
  · exact exists_2457
  · exact exists_2458
  · exact exists_2459
  · exact exists_2460
  · exact exists_2461
  · exact exists_2462
  · exact exists_2463
  · exact exists_2464
  · exact exists_2465
  · exact exists_2466
  · exact exists_2467
  · exact exists_2468
  · exact exists_2469
  · exact exists_2470
  · exact exists_2471
  · exact exists_2472
  · exact exists_2473
  · exact exists_2474
  · exact exists_2475
private theorem block_2476_2500 (k : ℕ) (hlo : 2476 ≤ k) (hhi : k ≤ 2500) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2476
  · exact exists_2477
  · exact exists_2478
  · exact exists_2479
  · exact exists_2480
  · exact exists_2481
  · exact exists_2482
  · exact exists_2483
  · exact exists_2484
  · exact exists_2485
  · exact exists_2486
  · exact exists_2487
  · exact exists_2488
  · exact exists_2489
  · exact exists_2490
  · exact exists_2491
  · exact exists_2492
  · exact exists_2493
  · exact exists_2494
  · exact exists_2495
  · exact exists_2496
  · exact exists_2497
  · exact exists_2498
  · exact exists_2499
  · exact exists_2500

private theorem of_range (k : ℕ) (hlo : 2351 ≤ k) (hN : k ≤ 2500) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 2376 with h2376 | h2376
  · exact block_2351_2375 k hlo (Nat.lt_succ_iff.mp h2376)
  rcases Nat.lt_or_ge k 2401 with h2401 | h2401
  · exact block_2376_2400 k h2376 (Nat.lt_succ_iff.mp h2401)
  rcases Nat.lt_or_ge k 2426 with h2426 | h2426
  · exact block_2401_2425 k h2401 (Nat.lt_succ_iff.mp h2426)
  rcases Nat.lt_or_ge k 2451 with h2451 | h2451
  · exact block_2426_2450 k h2426 (Nat.lt_succ_iff.mp h2451)
  rcases Nat.lt_or_ge k 2476 with h2476 | h2476
  · exact block_2451_2475 k h2451 (Nat.lt_succ_iff.mp h2476)
  exact block_2476_2500 k h2476 hN

def H1 : Prop := ∀ k : ℕ, 2350 < k → k ≤ 2500 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 2500 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 2351 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2500
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
