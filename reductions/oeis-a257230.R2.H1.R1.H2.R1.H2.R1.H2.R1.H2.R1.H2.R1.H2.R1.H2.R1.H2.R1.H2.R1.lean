import OMAReductions.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 2500 (cases in [2351, 2500]). -/

namespace OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2351 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2351^2 ∧ 2351^2 < q ∧ q-p < 2351 :=
  ⟨5524867, 5527213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2352 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2352^2 ∧ 2352^2 < q ∧ q-p < 2352 :=
  ⟨5529581, 5531927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2353 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2353^2 ∧ 2353^2 < q ∧ q-p < 2353 :=
  ⟨5534261, 5536613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2354 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2354^2 ∧ 2354^2 < q ∧ q-p < 2354 :=
  ⟨5538989, 5541317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2355 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2355^2 ∧ 2355^2 < q ∧ q-p < 2355 :=
  ⟨5543701, 5546027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2356 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2356^2 ∧ 2356^2 < q ∧ q-p < 2356 :=
  ⟨5548421, 5550739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2357 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2357^2 ∧ 2357^2 < q ∧ q-p < 2357 :=
  ⟨5553109, 5555461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2358 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2358^2 ∧ 2358^2 < q ∧ q-p < 2358 :=
  ⟨5557813, 5560169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2359 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2359^2 ∧ 2359^2 < q ∧ q-p < 2359 :=
  ⟨5562551, 5564887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2360 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2360^2 ∧ 2360^2 < q ∧ q-p < 2360 :=
  ⟨5567249, 5569601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2361 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2361^2 ∧ 2361^2 < q ∧ q-p < 2361 :=
  ⟨5571989, 5574343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2362 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2362^2 ∧ 2362^2 < q ∧ q-p < 2362 :=
  ⟨5576693, 5579053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2363 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2363^2 ∧ 2363^2 < q ∧ q-p < 2363 :=
  ⟨5581447, 5583791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2364 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2364^2 ∧ 2364^2 < q ∧ q-p < 2364 :=
  ⟨5586151, 5588501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2365 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2365^2 ∧ 2365^2 < q ∧ q-p < 2365 :=
  ⟨5590873, 5593229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2366 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2366^2 ∧ 2366^2 < q ∧ q-p < 2366 :=
  ⟨5595599, 5597959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2367 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2367^2 ∧ 2367^2 < q ∧ q-p < 2367 :=
  ⟨5600333, 5602693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2368 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2368^2 ∧ 2368^2 < q ∧ q-p < 2368 :=
  ⟨5605099, 5607439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2369 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2369^2 ∧ 2369^2 < q ∧ q-p < 2369 :=
  ⟨5609809, 5612177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2370 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2370^2 ∧ 2370^2 < q ∧ q-p < 2370 :=
  ⟨5614547, 5616907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2371 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2371^2 ∧ 2371^2 < q ∧ q-p < 2371 :=
  ⟨5619287, 5621653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2372 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2372^2 ∧ 2372^2 < q ∧ q-p < 2372 :=
  ⟨5624023, 5626391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2373 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2373^2 ∧ 2373^2 < q ∧ q-p < 2373 :=
  ⟨5628797, 5631169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2374 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2374^2 ∧ 2374^2 < q ∧ q-p < 2374 :=
  ⟨5633549, 5635921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2375 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2375^2 ∧ 2375^2 < q ∧ q-p < 2375 :=
  ⟨5638277, 5640629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2376 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2376^2 ∧ 2376^2 < q ∧ q-p < 2376 :=
  ⟨5643041, 5645383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2377 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2377^2 ∧ 2377^2 < q ∧ q-p < 2377 :=
  ⟨5647771, 5650133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2378 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2378^2 ∧ 2378^2 < q ∧ q-p < 2378 :=
  ⟨5652539, 5654911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2379 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2379^2 ∧ 2379^2 < q ∧ q-p < 2379 :=
  ⟨5657297, 5659651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2380 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2380^2 ∧ 2380^2 < q ∧ q-p < 2380 :=
  ⟨5662039, 5664401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2381 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2381^2 ∧ 2381^2 < q ∧ q-p < 2381 :=
  ⟨5666819, 5669189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2382 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2382^2 ∧ 2382^2 < q ∧ q-p < 2382 :=
  ⟨5671553, 5673929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2383 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2383^2 ∧ 2383^2 < q ∧ q-p < 2383 :=
  ⟨5676367, 5678713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2384 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2384^2 ∧ 2384^2 < q ∧ q-p < 2384 :=
  ⟨5681089, 5683463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2385 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2385^2 ∧ 2385^2 < q ∧ q-p < 2385 :=
  ⟨5685863, 5688247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2386 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2386^2 ∧ 2386^2 < q ∧ q-p < 2386 :=
  ⟨5690651, 5693021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2387 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2387^2 ∧ 2387^2 < q ∧ q-p < 2387 :=
  ⟨5695409, 5697793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2388 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2388^2 ∧ 2388^2 < q ∧ q-p < 2388 :=
  ⟨5700179, 5702563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2389 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2389^2 ∧ 2389^2 < q ∧ q-p < 2389 :=
  ⟨5704969, 5707357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2390 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2390^2 ∧ 2390^2 < q ∧ q-p < 2390 :=
  ⟨5709751, 5712121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2391 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2391^2 ∧ 2391^2 < q ∧ q-p < 2391 :=
  ⟨5714507, 5716897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2392 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2392^2 ∧ 2392^2 < q ∧ q-p < 2392 :=
  ⟨5719303, 5721689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2393 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2393^2 ∧ 2393^2 < q ∧ q-p < 2393 :=
  ⟨5724097, 5726459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2394 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2394^2 ∧ 2394^2 < q ∧ q-p < 2394 :=
  ⟨5728867, 5731259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2395 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2395^2 ∧ 2395^2 < q ∧ q-p < 2395 :=
  ⟨5733691, 5736067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2396 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2396^2 ∧ 2396^2 < q ∧ q-p < 2396 :=
  ⟨5738449, 5740829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2397 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2397^2 ∧ 2397^2 < q ∧ q-p < 2397 :=
  ⟨5743253, 5745629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2398 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2398^2 ∧ 2398^2 < q ∧ q-p < 2398 :=
  ⟨5748047, 5750441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2399 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2399^2 ∧ 2399^2 < q ∧ q-p < 2399 :=
  ⟨5752823, 5755207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2400 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2400^2 ∧ 2400^2 < q ∧ q-p < 2400 :=
  ⟨5757617, 5760011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2401 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2401^2 ∧ 2401^2 < q ∧ q-p < 2401 :=
  ⟨5762429, 5764817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2402 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2402^2 ∧ 2402^2 < q ∧ q-p < 2402 :=
  ⟨5767253, 5769649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2403 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2403^2 ∧ 2403^2 < q ∧ q-p < 2403 :=
  ⟨5772043, 5774411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2404 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2404^2 ∧ 2404^2 < q ∧ q-p < 2404 :=
  ⟨5776831, 5779217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2405 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2405^2 ∧ 2405^2 < q ∧ q-p < 2405 :=
  ⟨5781653, 5784047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2406 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2406^2 ∧ 2406^2 < q ∧ q-p < 2406 :=
  ⟨5786441, 5788837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2407 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2407^2 ∧ 2407^2 < q ∧ q-p < 2407 :=
  ⟨5791249, 5793653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2408 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2408^2 ∧ 2408^2 < q ∧ q-p < 2408 :=
  ⟨5796061, 5798467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2409 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2409^2 ∧ 2409^2 < q ∧ q-p < 2409 :=
  ⟨5800889, 5803283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2410 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2410^2 ∧ 2410^2 < q ∧ q-p < 2410 :=
  ⟨5805719, 5808107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2411 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2411^2 ∧ 2411^2 < q ∧ q-p < 2411 :=
  ⟨5810521, 5812927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2412 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2412^2 ∧ 2412^2 < q ∧ q-p < 2412 :=
  ⟨5815361, 5817751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2413 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2413^2 ∧ 2413^2 < q ∧ q-p < 2413 :=
  ⟨5820187, 5822573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2414 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2414^2 ∧ 2414^2 < q ∧ q-p < 2414 :=
  ⟨5825009, 5827399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2415 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2415^2 ∧ 2415^2 < q ∧ q-p < 2415 :=
  ⟨5829847, 5832257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2416 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2416^2 ∧ 2416^2 < q ∧ q-p < 2416 :=
  ⟨5834657, 5837063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2417 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2417^2 ∧ 2417^2 < q ∧ q-p < 2417 :=
  ⟨5839511, 5841907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2418 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2418^2 ∧ 2418^2 < q ∧ q-p < 2418 :=
  ⟨5844331, 5846747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2419 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2419^2 ∧ 2419^2 < q ∧ q-p < 2419 :=
  ⟨5849171, 5851589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2420 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2420^2 ∧ 2420^2 < q ∧ q-p < 2420 :=
  ⟨5853989, 5856401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2421 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2421^2 ∧ 2421^2 < q ∧ q-p < 2421 :=
  ⟨5858833, 5861249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2422 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2422^2 ∧ 2422^2 < q ∧ q-p < 2422 :=
  ⟨5863679, 5866097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2423 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2423^2 ∧ 2423^2 < q ∧ q-p < 2423 :=
  ⟨5868521, 5870939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2424 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2424^2 ∧ 2424^2 < q ∧ q-p < 2424 :=
  ⟨5873359, 5875781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2425 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2425^2 ∧ 2425^2 < q ∧ q-p < 2425 :=
  ⟨5878219, 5880629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2426 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2426^2 ∧ 2426^2 < q ∧ q-p < 2426 :=
  ⟨5883077, 5885483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2427 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2427^2 ∧ 2427^2 < q ∧ q-p < 2427 :=
  ⟨5887927, 5890337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2428 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2428^2 ∧ 2428^2 < q ∧ q-p < 2428 :=
  ⟨5892791, 5895203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2429 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2429^2 ∧ 2429^2 < q ∧ q-p < 2429 :=
  ⟨5897621, 5900047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2430 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2430^2 ∧ 2430^2 < q ∧ q-p < 2430 :=
  ⟨5902487, 5904901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2431 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2431^2 ∧ 2431^2 < q ∧ q-p < 2431 :=
  ⟨5907337, 5909767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2432 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2432^2 ∧ 2432^2 < q ∧ q-p < 2432 :=
  ⟨5912239, 5914627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2433 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2433^2 ∧ 2433^2 < q ∧ q-p < 2433 :=
  ⟨5917099, 5919491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2434 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2434^2 ∧ 2434^2 < q ∧ q-p < 2434 :=
  ⟨5921957, 5924383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2435 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2435^2 ∧ 2435^2 < q ∧ q-p < 2435 :=
  ⟨5926853, 5929283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2436 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2436^2 ∧ 2436^2 < q ∧ q-p < 2436 :=
  ⟨5931697, 5934107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2437 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2437^2 ∧ 2437^2 < q ∧ q-p < 2437 :=
  ⟨5936563, 5938993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2438 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2438^2 ∧ 2438^2 < q ∧ q-p < 2438 :=
  ⟨5941447, 5943851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2439 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2439^2 ∧ 2439^2 < q ∧ q-p < 2439 :=
  ⟨5946323, 5948753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2440 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2440^2 ∧ 2440^2 < q ∧ q-p < 2440 :=
  ⟨5951189, 5953603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2441 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2441^2 ∧ 2441^2 < q ∧ q-p < 2441 :=
  ⟨5956073, 5958499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2442 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2442^2 ∧ 2442^2 < q ∧ q-p < 2442 :=
  ⟨5960951, 5963381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2443 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2443^2 ∧ 2443^2 < q ∧ q-p < 2443 :=
  ⟨5965819, 5968253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2444 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2444^2 ∧ 2444^2 < q ∧ q-p < 2444 :=
  ⟨5970697, 5973139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2445 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2445^2 ∧ 2445^2 < q ∧ q-p < 2445 :=
  ⟨5975617, 5978047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2446 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2446^2 ∧ 2446^2 < q ∧ q-p < 2446 :=
  ⟨5980493, 5982931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2447 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2447^2 ∧ 2447^2 < q ∧ q-p < 2447 :=
  ⟨5985389, 5987819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2448 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2448^2 ∧ 2448^2 < q ∧ q-p < 2448 :=
  ⟨5990293, 5992717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2449 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2449^2 ∧ 2449^2 < q ∧ q-p < 2449 :=
  ⟨5995163, 5997611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2450 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2450^2 ∧ 2450^2 < q ∧ q-p < 2450 :=
  ⟨6000061, 6002509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2451 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2451^2 ∧ 2451^2 < q ∧ q-p < 2451 :=
  ⟨6004963, 6007403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2452 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2452^2 ∧ 2452^2 < q ∧ q-p < 2452 :=
  ⟨6009863, 6012313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2453 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2453^2 ∧ 2453^2 < q ∧ q-p < 2453 :=
  ⟨6014777, 6017213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2454 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2454^2 ∧ 2454^2 < q ∧ q-p < 2454 :=
  ⟨6019667, 6022117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2455 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2455^2 ∧ 2455^2 < q ∧ q-p < 2455 :=
  ⟨6024583, 6027037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2456 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2456^2 ∧ 2456^2 < q ∧ q-p < 2456 :=
  ⟨6029497, 6031937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2457 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2457^2 ∧ 2457^2 < q ∧ q-p < 2457 :=
  ⟨6034403, 6036857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2458 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2458^2 ∧ 2458^2 < q ∧ q-p < 2458 :=
  ⟨6039367, 6041809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2459 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2459^2 ∧ 2459^2 < q ∧ q-p < 2459 :=
  ⟨6044249, 6046697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2460 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2460^2 ∧ 2460^2 < q ∧ q-p < 2460 :=
  ⟨6049151, 6051601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2461 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2461^2 ∧ 2461^2 < q ∧ q-p < 2461 :=
  ⟨6054089, 6056543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2462 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2462^2 ∧ 2462^2 < q ∧ q-p < 2462 :=
  ⟨6059003, 6061459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2463 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2463^2 ∧ 2463^2 < q ∧ q-p < 2463 :=
  ⟨6063931, 6066383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2464 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2464^2 ∧ 2464^2 < q ∧ q-p < 2464 :=
  ⟨6068857, 6071297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2465 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2465^2 ∧ 2465^2 < q ∧ q-p < 2465 :=
  ⟨6073813, 6076229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2466 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2466^2 ∧ 2466^2 < q ∧ q-p < 2466 :=
  ⟨6078731, 6081181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2467 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2467^2 ∧ 2467^2 < q ∧ q-p < 2467 :=
  ⟨6083659, 6086117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2468 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2468^2 ∧ 2468^2 < q ∧ q-p < 2468 :=
  ⟨6088561, 6091027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2469 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2469^2 ∧ 2469^2 < q ∧ q-p < 2469 :=
  ⟨6093511, 6095977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2470 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2470^2 ∧ 2470^2 < q ∧ q-p < 2470 :=
  ⟨6098447, 6100901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2471 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2471^2 ∧ 2471^2 < q ∧ q-p < 2471 :=
  ⟨6103423, 6105877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2472 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2472^2 ∧ 2472^2 < q ∧ q-p < 2472 :=
  ⟨6108341, 6110789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2473 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2473^2 ∧ 2473^2 < q ∧ q-p < 2473 :=
  ⟨6113273, 6115741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2474 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2474^2 ∧ 2474^2 < q ∧ q-p < 2474 :=
  ⟨6118219, 6120689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2475 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2475^2 ∧ 2475^2 < q ∧ q-p < 2475 :=
  ⟨6123191, 6125653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2476 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2476^2 ∧ 2476^2 < q ∧ q-p < 2476 :=
  ⟨6128137, 6130603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2477 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2477^2 ∧ 2477^2 < q ∧ q-p < 2477 :=
  ⟨6133069, 6135533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2478 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2478^2 ∧ 2478^2 < q ∧ q-p < 2478 :=
  ⟨6138113, 6140521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2479 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2479^2 ∧ 2479^2 < q ∧ q-p < 2479 :=
  ⟨6142987, 6145457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2480 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2480^2 ∧ 2480^2 < q ∧ q-p < 2480 :=
  ⟨6147937, 6150409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2481 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2481^2 ∧ 2481^2 < q ∧ q-p < 2481 :=
  ⟨6152947, 6155417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2482 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2482^2 ∧ 2482^2 < q ∧ q-p < 2482 :=
  ⟨6157861, 6160331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2483 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2483^2 ∧ 2483^2 < q ∧ q-p < 2483 :=
  ⟨6162829, 6165307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2484 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2484^2 ∧ 2484^2 < q ∧ q-p < 2484 :=
  ⟨6167839, 6170317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2485 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2485^2 ∧ 2485^2 < q ∧ q-p < 2485 :=
  ⟨6172753, 6175229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2486 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2486^2 ∧ 2486^2 < q ∧ q-p < 2486 :=
  ⟨6177739, 6180199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2487 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2487^2 ∧ 2487^2 < q ∧ q-p < 2487 :=
  ⟨6182717, 6185171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2488 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2488^2 ∧ 2488^2 < q ∧ q-p < 2488 :=
  ⟨6187661, 6190147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2489 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2489^2 ∧ 2489^2 < q ∧ q-p < 2489 :=
  ⟨6192671, 6195143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2490 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2490^2 ∧ 2490^2 < q ∧ q-p < 2490 :=
  ⟨6197641, 6200107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2491 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2491^2 ∧ 2491^2 < q ∧ q-p < 2491 :=
  ⟨6202601, 6205091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2492 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2492^2 ∧ 2492^2 < q ∧ q-p < 2492 :=
  ⟨6207577, 6210067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2493 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2493^2 ∧ 2493^2 < q ∧ q-p < 2493 :=
  ⟨6212561, 6215051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2494 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2494^2 ∧ 2494^2 < q ∧ q-p < 2494 :=
  ⟨6217633, 6220043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2495 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2495^2 ∧ 2495^2 < q ∧ q-p < 2495 :=
  ⟨6222551, 6225029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2496 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2496^2 ∧ 2496^2 < q ∧ q-p < 2496 :=
  ⟨6227527, 6230017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2497 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2497^2 ∧ 2497^2 < q ∧ q-p < 2497 :=
  ⟨6232531, 6235013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2498 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2498^2 ∧ 2498^2 < q ∧ q-p < 2498 :=
  ⟨6237527, 6240007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2499 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2499^2 ∧ 2499^2 < q ∧ q-p < 2499 :=
  ⟨6242527, 6245011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2500 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2500^2 ∧ 2500^2 < q ∧ q-p < 2500 :=
  ⟨6247519, 6250009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2351_2375 (k : ℕ) (hlo : 2351 ≤ k) (hhi : k ≤ 2375) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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

def H1 : Prop := ∀ k : ℕ, 2350 < k → k ≤ 2500 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 2500 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 2351 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2500
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
