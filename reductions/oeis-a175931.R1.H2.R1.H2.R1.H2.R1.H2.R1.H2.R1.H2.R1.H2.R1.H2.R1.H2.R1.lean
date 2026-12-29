import OMAReductions.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a175931.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 5439 (cases in [5290, 5439]). -/

namespace OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5290 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5290 ∧ 2*v < 5290 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5290-u)-1).Prime ∧ (6*(5290-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5290-v)-1).Prime ∧ (6*(5290-v)+1).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5291 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5291 ∧ 2*v < 5291 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5291-u)-1).Prime ∧ (6*(5291-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5291-v)-1).Prime ∧ (6*(5291-v)+1).Prime :=
  ⟨3, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5292 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5292 ∧ 2*v < 5292 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5292-u)-1).Prime ∧ (6*(5292-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5292-v)-1).Prime ∧ (6*(5292-v)+1).Prime :=
  ⟨5, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5293 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5293 ∧ 2*v < 5293 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5293-u)-1).Prime ∧ (6*(5293-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5293-v)-1).Prime ∧ (6*(5293-v)+1).Prime :=
  ⟨5, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5294 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5294 ∧ 2*v < 5294 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5294-u)-1).Prime ∧ (6*(5294-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5294-v)-1).Prime ∧ (6*(5294-v)+1).Prime :=
  ⟨7, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5295 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5295 ∧ 2*v < 5295 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5295-u)-1).Prime ∧ (6*(5295-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5295-v)-1).Prime ∧ (6*(5295-v)+1).Prime :=
  ⟨7, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5296 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5296 ∧ 2*v < 5296 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5296-u)-1).Prime ∧ (6*(5296-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5296-v)-1).Prime ∧ (6*(5296-v)+1).Prime :=
  ⟨1, 578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5297 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5297 ∧ 2*v < 5297 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5297-u)-1).Prime ∧ (6*(5297-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5297-v)-1).Prime ∧ (6*(5297-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5298 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5298 ∧ 2*v < 5298 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5298-u)-1).Prime ∧ (6*(5298-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5298-v)-1).Prime ∧ (6*(5298-v)+1).Prime :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5299 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5299 ∧ 2*v < 5299 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5299-u)-1).Prime ∧ (6*(5299-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5299-v)-1).Prime ∧ (6*(5299-v)+1).Prime :=
  ⟨12, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5300 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5300 ∧ 2*v < 5300 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5300-u)-1).Prime ∧ (6*(5300-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5300-v)-1).Prime ∧ (6*(5300-v)+1).Prime :=
  ⟨5, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5301 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5301 ∧ 2*v < 5301 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5301-u)-1).Prime ∧ (6*(5301-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5301-v)-1).Prime ∧ (6*(5301-v)+1).Prime :=
  ⟨278, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5302 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5302 ∧ 2*v < 5302 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5302-u)-1).Prime ∧ (6*(5302-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5302-v)-1).Prime ∧ (6*(5302-v)+1).Prime :=
  ⟨7, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5303 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5303 ∧ 2*v < 5303 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5303-u)-1).Prime ∧ (6*(5303-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5303-v)-1).Prime ∧ (6*(5303-v)+1).Prime :=
  ⟨95, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5304 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5304 ∧ 2*v < 5304 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5304-u)-1).Prime ∧ (6*(5304-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5304-v)-1).Prime ∧ (6*(5304-v)+1).Prime :=
  ⟨17, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5305 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5305 ∧ 2*v < 5305 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5305-u)-1).Prime ∧ (6*(5305-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5305-v)-1).Prime ∧ (6*(5305-v)+1).Prime :=
  ⟨10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5306 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5306 ∧ 2*v < 5306 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5306-u)-1).Prime ∧ (6*(5306-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5306-v)-1).Prime ∧ (6*(5306-v)+1).Prime :=
  ⟨18, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5307 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5307 ∧ 2*v < 5307 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5307-u)-1).Prime ∧ (6*(5307-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5307-v)-1).Prime ∧ (6*(5307-v)+1).Prime :=
  ⟨12, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5308 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5308 ∧ 2*v < 5308 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5308-u)-1).Prime ∧ (6*(5308-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5308-v)-1).Prime ∧ (6*(5308-v)+1).Prime :=
  ⟨100, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5309 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5309 ∧ 2*v < 5309 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5309-u)-1).Prime ∧ (6*(5309-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5309-v)-1).Prime ∧ (6*(5309-v)+1).Prime :=
  ⟨1, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5310 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5310 ∧ 2*v < 5310 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5310-u)-1).Prime ∧ (6*(5310-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5310-v)-1).Prime ∧ (6*(5310-v)+1).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5311 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5311 ∧ 2*v < 5311 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5311-u)-1).Prime ∧ (6*(5311-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5311-v)-1).Prime ∧ (6*(5311-v)+1).Prime :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5312 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5312 ∧ 2*v < 5312 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5312-u)-1).Prime ∧ (6*(5312-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5312-v)-1).Prime ∧ (6*(5312-v)+1).Prime :=
  ⟨17, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5313 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5313 ∧ 2*v < 5313 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5313-u)-1).Prime ∧ (6*(5313-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5313-v)-1).Prime ∧ (6*(5313-v)+1).Prime :=
  ⟨5, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5314 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5314 ∧ 2*v < 5314 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5314-u)-1).Prime ∧ (6*(5314-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5314-v)-1).Prime ∧ (6*(5314-v)+1).Prime :=
  ⟨172, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5315 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5315 ∧ 2*v < 5315 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5315-u)-1).Prime ∧ (6*(5315-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5315-v)-1).Prime ∧ (6*(5315-v)+1).Prime :=
  ⟨7, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5316 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5316 ∧ 2*v < 5316 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5316-u)-1).Prime ∧ (6*(5316-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5316-v)-1).Prime ∧ (6*(5316-v)+1).Prime :=
  ⟨238, 448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5317 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5317 ∧ 2*v < 5317 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5317-u)-1).Prime ∧ (6*(5317-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5317-v)-1).Prime ∧ (6*(5317-v)+1).Prime :=
  ⟨30, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5318 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5318 ∧ 2*v < 5318 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5318-u)-1).Prime ∧ (6*(5318-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5318-v)-1).Prime ∧ (6*(5318-v)+1).Prime :=
  ⟨10, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5319 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5319 ∧ 2*v < 5319 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5319-u)-1).Prime ∧ (6*(5319-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5319-v)-1).Prime ∧ (6*(5319-v)+1).Prime :=
  ⟨32, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5320 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5320 ∧ 2*v < 5320 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5320-u)-1).Prime ∧ (6*(5320-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5320-v)-1).Prime ∧ (6*(5320-v)+1).Prime :=
  ⟨12, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5321 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5321 ∧ 2*v < 5321 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5321-u)-1).Prime ∧ (6*(5321-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5321-v)-1).Prime ∧ (6*(5321-v)+1).Prime :=
  ⟨33, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5322 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5322 ∧ 2*v < 5322 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5322-u)-1).Prime ∧ (6*(5322-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5322-v)-1).Prime ∧ (6*(5322-v)+1).Prime :=
  ⟨70, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5323 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5323 ∧ 2*v < 5323 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5323-u)-1).Prime ∧ (6*(5323-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5323-v)-1).Prime ∧ (6*(5323-v)+1).Prime :=
  ⟨103, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5324 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5324 ∧ 2*v < 5324 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5324-u)-1).Prime ∧ (6*(5324-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5324-v)-1).Prime ∧ (6*(5324-v)+1).Prime :=
  ⟨72, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5325 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5325 ∧ 2*v < 5325 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5325-u)-1).Prime ∧ (6*(5325-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5325-v)-1).Prime ∧ (6*(5325-v)+1).Prime :=
  ⟨17, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5326 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5326 ∧ 2*v < 5326 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5326-u)-1).Prime ∧ (6*(5326-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5326-v)-1).Prime ∧ (6*(5326-v)+1).Prime :=
  ⟨18, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5327 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5327 ∧ 2*v < 5327 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5327-u)-1).Prime ∧ (6*(5327-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5327-v)-1).Prime ∧ (6*(5327-v)+1).Prime :=
  ⟨32, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5328 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5328 ∧ 2*v < 5328 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5328-u)-1).Prime ∧ (6*(5328-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5328-v)-1).Prime ∧ (6*(5328-v)+1).Prime :=
  ⟨33, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5329 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5329 ∧ 2*v < 5329 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5329-u)-1).Prime ∧ (6*(5329-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5329-v)-1).Prime ∧ (6*(5329-v)+1).Prime :=
  ⟨72, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5330 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5330 ∧ 2*v < 5330 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5330-u)-1).Prime ∧ (6*(5330-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5330-v)-1).Prime ∧ (6*(5330-v)+1).Prime :=
  ⟨110, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5331 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5331 ∧ 2*v < 5331 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5331-u)-1).Prime ∧ (6*(5331-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5331-v)-1).Prime ∧ (6*(5331-v)+1).Prime :=
  ⟨23, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5332 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5332 ∧ 2*v < 5332 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5332-u)-1).Prime ∧ (6*(5332-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5332-v)-1).Prime ∧ (6*(5332-v)+1).Prime :=
  ⟨45, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5333 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5333 ∧ 2*v < 5333 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5333-u)-1).Prime ∧ (6*(5333-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5333-v)-1).Prime ∧ (6*(5333-v)+1).Prime :=
  ⟨25, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5334 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5334 ∧ 2*v < 5334 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5334-u)-1).Prime ∧ (6*(5334-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5334-v)-1).Prime ∧ (6*(5334-v)+1).Prime :=
  ⟨47, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5335 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5335 ∧ 2*v < 5335 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5335-u)-1).Prime ∧ (6*(5335-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5335-v)-1).Prime ∧ (6*(5335-v)+1).Prime :=
  ⟨40, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5336 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5336 ∧ 2*v < 5336 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5336-u)-1).Prime ∧ (6*(5336-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5336-v)-1).Prime ∧ (6*(5336-v)+1).Prime :=
  ⟨313, 578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5337 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5337 ∧ 2*v < 5337 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5337-u)-1).Prime ∧ (6*(5337-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5337-v)-1).Prime ∧ (6*(5337-v)+1).Prime :=
  ⟨192, 322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5338 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5338 ∧ 2*v < 5338 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5338-u)-1).Prime ∧ (6*(5338-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5338-v)-1).Prime ∧ (6*(5338-v)+1).Prime :=
  ⟨30, 378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5339 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5339 ∧ 2*v < 5339 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5339-u)-1).Prime ∧ (6*(5339-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5339-v)-1).Prime ∧ (6*(5339-v)+1).Prime :=
  ⟨1, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5340 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5340 ∧ 2*v < 5340 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5340-u)-1).Prime ∧ (6*(5340-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5340-v)-1).Prime ∧ (6*(5340-v)+1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5341 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5341 ∧ 2*v < 5341 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5341-u)-1).Prime ∧ (6*(5341-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5341-v)-1).Prime ∧ (6*(5341-v)+1).Prime :=
  ⟨3, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5342 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5342 ∧ 2*v < 5342 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5342-u)-1).Prime ∧ (6*(5342-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5342-v)-1).Prime ∧ (6*(5342-v)+1).Prime :=
  ⟨47, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5343 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5343 ∧ 2*v < 5343 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5343-u)-1).Prime ∧ (6*(5343-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5343-v)-1).Prime ∧ (6*(5343-v)+1).Prime :=
  ⟨5, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5344 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5344 ∧ 2*v < 5344 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5344-u)-1).Prime ∧ (6*(5344-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5344-v)-1).Prime ∧ (6*(5344-v)+1).Prime :=
  ⟨1, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5345 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5345 ∧ 2*v < 5345 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5345-u)-1).Prime ∧ (6*(5345-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5345-v)-1).Prime ∧ (6*(5345-v)+1).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5346 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5346 ∧ 2*v < 5346 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5346-u)-1).Prime ∧ (6*(5346-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5346-v)-1).Prime ∧ (6*(5346-v)+1).Prime :=
  ⟨3, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5347 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5347 ∧ 2*v < 5347 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5347-u)-1).Prime ∧ (6*(5347-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5347-v)-1).Prime ∧ (6*(5347-v)+1).Prime :=
  ⟨52, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5348 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5348 ∧ 2*v < 5348 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5348-u)-1).Prime ∧ (6*(5348-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5348-v)-1).Prime ∧ (6*(5348-v)+1).Prime :=
  ⟨5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5349 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5349 ∧ 2*v < 5349 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5349-u)-1).Prime ∧ (6*(5349-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5349-v)-1).Prime ∧ (6*(5349-v)+1).Prime :=
  ⟨347, 872, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5350 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5350 ∧ 2*v < 5350 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5350-u)-1).Prime ∧ (6*(5350-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5350-v)-1).Prime ∧ (6*(5350-v)+1).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5351 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5351 ∧ 2*v < 5351 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5351-u)-1).Prime ∧ (6*(5351-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5351-v)-1).Prime ∧ (6*(5351-v)+1).Prime :=
  ⟨143, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5352 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5352 ∧ 2*v < 5352 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5352-u)-1).Prime ∧ (6*(5352-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5352-v)-1).Prime ∧ (6*(5352-v)+1).Prime :=
  ⟨95, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5353 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5353 ∧ 2*v < 5353 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5353-u)-1).Prime ∧ (6*(5353-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5353-v)-1).Prime ∧ (6*(5353-v)+1).Prime :=
  ⟨10, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5354 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5354 ∧ 2*v < 5354 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5354-u)-1).Prime ∧ (6*(5354-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5354-v)-1).Prime ∧ (6*(5354-v)+1).Prime :=
  ⟨1, 352, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5355 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5355 ∧ 2*v < 5355 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5355-u)-1).Prime ∧ (6*(5355-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5355-v)-1).Prime ∧ (6*(5355-v)+1).Prime :=
  ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5356 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5356 ∧ 2*v < 5356 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5356-u)-1).Prime ∧ (6*(5356-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5356-v)-1).Prime ∧ (6*(5356-v)+1).Prime :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5357 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5357 ∧ 2*v < 5357 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5357-u)-1).Prime ∧ (6*(5357-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5357-v)-1).Prime ∧ (6*(5357-v)+1).Prime :=
  ⟨70, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5358 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5358 ∧ 2*v < 5358 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5358-u)-1).Prime ∧ (6*(5358-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5358-v)-1).Prime ∧ (6*(5358-v)+1).Prime :=
  ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5359 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5359 ∧ 2*v < 5359 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5359-u)-1).Prime ∧ (6*(5359-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5359-v)-1).Prime ∧ (6*(5359-v)+1).Prime :=
  ⟨2, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5360 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5360 ∧ 2*v < 5360 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5360-u)-1).Prime ∧ (6*(5360-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5360-v)-1).Prime ∧ (6*(5360-v)+1).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5361 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5361 ∧ 2*v < 5361 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5361-u)-1).Prime ∧ (6*(5361-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5361-v)-1).Prime ∧ (6*(5361-v)+1).Prime :=
  ⟨18, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5362 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5362 ∧ 2*v < 5362 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5362-u)-1).Prime ∧ (6*(5362-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5362-v)-1).Prime ∧ (6*(5362-v)+1).Prime :=
  ⟨5, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5363 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5363 ∧ 2*v < 5363 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5363-u)-1).Prime ∧ (6*(5363-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5363-v)-1).Prime ∧ (6*(5363-v)+1).Prime :=
  ⟨10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5364 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5364 ∧ 2*v < 5364 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5364-u)-1).Prime ∧ (6*(5364-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5364-v)-1).Prime ∧ (6*(5364-v)+1).Prime :=
  ⟨7, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5365 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5365 ∧ 2*v < 5365 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5365-u)-1).Prime ∧ (6*(5365-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5365-v)-1).Prime ∧ (6*(5365-v)+1).Prime :=
  ⟨12, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5366 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5366 ∧ 2*v < 5366 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5366-u)-1).Prime ∧ (6*(5366-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5366-v)-1).Prime ∧ (6*(5366-v)+1).Prime :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5367 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5367 ∧ 2*v < 5367 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5367-u)-1).Prime ∧ (6*(5367-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5367-v)-1).Prime ∧ (6*(5367-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5368 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5368 ∧ 2*v < 5368 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5368-u)-1).Prime ∧ (6*(5368-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5368-v)-1).Prime ∧ (6*(5368-v)+1).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5369 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5369 ∧ 2*v < 5369 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5369-u)-1).Prime ∧ (6*(5369-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5369-v)-1).Prime ∧ (6*(5369-v)+1).Prime :=
  ⟨12, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5370 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5370 ∧ 2*v < 5370 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5370-u)-1).Prime ∧ (6*(5370-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5370-v)-1).Prime ∧ (6*(5370-v)+1).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5371 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5371 ∧ 2*v < 5371 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5371-u)-1).Prime ∧ (6*(5371-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5371-v)-1).Prime ∧ (6*(5371-v)+1).Prime :=
  ⟨18, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5372 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5372 ∧ 2*v < 5372 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5372-u)-1).Prime ∧ (6*(5372-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5372-v)-1).Prime ∧ (6*(5372-v)+1).Prime :=
  ⟨7, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5373 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5373 ∧ 2*v < 5373 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5373-u)-1).Prime ∧ (6*(5373-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5373-v)-1).Prime ∧ (6*(5373-v)+1).Prime :=
  ⟨30, 655, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5374 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5374 ∧ 2*v < 5374 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5374-u)-1).Prime ∧ (6*(5374-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5374-v)-1).Prime ∧ (6*(5374-v)+1).Prime :=
  ⟨17, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5375 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5375 ∧ 2*v < 5375 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5375-u)-1).Prime ∧ (6*(5375-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5375-v)-1).Prime ∧ (6*(5375-v)+1).Prime :=
  ⟨10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5376 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5376 ∧ 2*v < 5376 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5376-u)-1).Prime ∧ (6*(5376-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5376-v)-1).Prime ∧ (6*(5376-v)+1).Prime :=
  ⟨23, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5377 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5377 ∧ 2*v < 5377 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5377-u)-1).Prime ∧ (6*(5377-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5377-v)-1).Prime ∧ (6*(5377-v)+1).Prime :=
  ⟨12, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5378 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5378 ∧ 2*v < 5378 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5378-u)-1).Prime ∧ (6*(5378-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5378-v)-1).Prime ∧ (6*(5378-v)+1).Prime :=
  ⟨25, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5379 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5379 ∧ 2*v < 5379 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5379-u)-1).Prime ∧ (6*(5379-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5379-v)-1).Prime ∧ (6*(5379-v)+1).Prime :=
  ⟨147, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5380 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5380 ∧ 2*v < 5380 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5380-u)-1).Prime ∧ (6*(5380-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5380-v)-1).Prime ∧ (6*(5380-v)+1).Prime :=
  ⟨23, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5381 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5381 ∧ 2*v < 5381 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5381-u)-1).Prime ∧ (6*(5381-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5381-v)-1).Prime ∧ (6*(5381-v)+1).Prime :=
  ⟨38, 758, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5382 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5382 ∧ 2*v < 5382 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5382-u)-1).Prime ∧ (6*(5382-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5382-v)-1).Prime ∧ (6*(5382-v)+1).Prime :=
  ⟨17, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5383 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5383 ∧ 2*v < 5383 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5383-u)-1).Prime ∧ (6*(5383-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5383-v)-1).Prime ∧ (6*(5383-v)+1).Prime :=
  ⟨18, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5384 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5384 ∧ 2*v < 5384 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5384-u)-1).Prime ∧ (6*(5384-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5384-v)-1).Prime ∧ (6*(5384-v)+1).Prime :=
  ⟨1, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5385 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5385 ∧ 2*v < 5385 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5385-u)-1).Prime ∧ (6*(5385-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5385-v)-1).Prime ∧ (6*(5385-v)+1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5386 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5386 ∧ 2*v < 5386 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5386-u)-1).Prime ∧ (6*(5386-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5386-v)-1).Prime ∧ (6*(5386-v)+1).Prime :=
  ⟨3, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5387 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5387 ∧ 2*v < 5387 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5387-u)-1).Prime ∧ (6*(5387-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5387-v)-1).Prime ∧ (6*(5387-v)+1).Prime :=
  ⟨30, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5388 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5388 ∧ 2*v < 5388 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5388-u)-1).Prime ∧ (6*(5388-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5388-v)-1).Prime ∧ (6*(5388-v)+1).Prime :=
  ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5389 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5389 ∧ 2*v < 5389 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5389-u)-1).Prime ∧ (6*(5389-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5389-v)-1).Prime ∧ (6*(5389-v)+1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5390 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5390 ∧ 2*v < 5390 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5390-u)-1).Prime ∧ (6*(5390-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5390-v)-1).Prime ∧ (6*(5390-v)+1).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5391 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5391 ∧ 2*v < 5391 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5391-u)-1).Prime ∧ (6*(5391-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5391-v)-1).Prime ∧ (6*(5391-v)+1).Prime :=
  ⟨38, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5392 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5392 ∧ 2*v < 5392 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5392-u)-1).Prime ∧ (6*(5392-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5392-v)-1).Prime ∧ (6*(5392-v)+1).Prime :=
  ⟨5, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5393 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5393 ∧ 2*v < 5393 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5393-u)-1).Prime ∧ (6*(5393-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5393-v)-1).Prime ∧ (6*(5393-v)+1).Prime :=
  ⟨10, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5394 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5394 ∧ 2*v < 5394 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5394-u)-1).Prime ∧ (6*(5394-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5394-v)-1).Prime ∧ (6*(5394-v)+1).Prime :=
  ⟨7, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5395 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5395 ∧ 2*v < 5395 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5395-u)-1).Prime ∧ (6*(5395-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5395-v)-1).Prime ∧ (6*(5395-v)+1).Prime :=
  ⟨12, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5396 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5396 ∧ 2*v < 5396 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5396-u)-1).Prime ∧ (6*(5396-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5396-v)-1).Prime ∧ (6*(5396-v)+1).Prime :=
  ⟨1, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5397 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5397 ∧ 2*v < 5397 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5397-u)-1).Prime ∧ (6*(5397-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5397-v)-1).Prime ∧ (6*(5397-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5398 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5398 ∧ 2*v < 5398 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5398-u)-1).Prime ∧ (6*(5398-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5398-v)-1).Prime ∧ (6*(5398-v)+1).Prime :=
  ⟨3, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5399 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5399 ∧ 2*v < 5399 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5399-u)-1).Prime ∧ (6*(5399-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5399-v)-1).Prime ∧ (6*(5399-v)+1).Prime :=
  ⟨12, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5400 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5400 ∧ 2*v < 5400 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5400-u)-1).Prime ∧ (6*(5400-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5400-v)-1).Prime ∧ (6*(5400-v)+1).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5401 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5401 ∧ 2*v < 5401 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5401-u)-1).Prime ∧ (6*(5401-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5401-v)-1).Prime ∧ (6*(5401-v)+1).Prime :=
  ⟨18, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5402 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5402 ∧ 2*v < 5402 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5402-u)-1).Prime ∧ (6*(5402-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5402-v)-1).Prime ∧ (6*(5402-v)+1).Prime :=
  ⟨7, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5403 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5403 ∧ 2*v < 5403 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5403-u)-1).Prime ∧ (6*(5403-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5403-v)-1).Prime ∧ (6*(5403-v)+1).Prime :=
  ⟨1, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5404 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5404 ∧ 2*v < 5404 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5404-u)-1).Prime ∧ (6*(5404-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5404-v)-1).Prime ∧ (6*(5404-v)+1).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5405 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5405 ∧ 2*v < 5405 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5405-u)-1).Prime ∧ (6*(5405-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5405-v)-1).Prime ∧ (6*(5405-v)+1).Prime :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5406 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5406 ∧ 2*v < 5406 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5406-u)-1).Prime ∧ (6*(5406-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5406-v)-1).Prime ∧ (6*(5406-v)+1).Prime :=
  ⟨23, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5407 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5407 ∧ 2*v < 5407 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5407-u)-1).Prime ∧ (6*(5407-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5407-v)-1).Prime ∧ (6*(5407-v)+1).Prime :=
  ⟨5, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5408 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5408 ∧ 2*v < 5408 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5408-u)-1).Prime ∧ (6*(5408-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5408-v)-1).Prime ∧ (6*(5408-v)+1).Prime :=
  ⟨1, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5409 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5409 ∧ 2*v < 5409 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5409-u)-1).Prime ∧ (6*(5409-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5409-v)-1).Prime ∧ (6*(5409-v)+1).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5410 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5410 ∧ 2*v < 5410 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5410-u)-1).Prime ∧ (6*(5410-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5410-v)-1).Prime ∧ (6*(5410-v)+1).Prime :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5411 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5411 ∧ 2*v < 5411 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5411-u)-1).Prime ∧ (6*(5411-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5411-v)-1).Prime ∧ (6*(5411-v)+1).Prime :=
  ⟨58, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5412 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5412 ∧ 2*v < 5412 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5412-u)-1).Prime ∧ (6*(5412-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5412-v)-1).Prime ∧ (6*(5412-v)+1).Prime :=
  ⟨5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5413 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5413 ∧ 2*v < 5413 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5413-u)-1).Prime ∧ (6*(5413-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5413-v)-1).Prime ∧ (6*(5413-v)+1).Prime :=
  ⟨18, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5414 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5414 ∧ 2*v < 5414 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5414-u)-1).Prime ∧ (6*(5414-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5414-v)-1).Prime ∧ (6*(5414-v)+1).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5415 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5415 ∧ 2*v < 5415 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5415-u)-1).Prime ∧ (6*(5415-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5415-v)-1).Prime ∧ (6*(5415-v)+1).Prime :=
  ⟨32, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5416 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5416 ∧ 2*v < 5416 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5416-u)-1).Prime ∧ (6*(5416-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5416-v)-1).Prime ∧ (6*(5416-v)+1).Prime :=
  ⟨33, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5417 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5417 ∧ 2*v < 5417 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5417-u)-1).Prime ∧ (6*(5417-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5417-v)-1).Prime ∧ (6*(5417-v)+1).Prime :=
  ⟨10, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5418 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5418 ∧ 2*v < 5418 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5418-u)-1).Prime ∧ (6*(5418-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5418-v)-1).Prime ∧ (6*(5418-v)+1).Prime :=
  ⟨23, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5419 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5419 ∧ 2*v < 5419 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5419-u)-1).Prime ∧ (6*(5419-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5419-v)-1).Prime ∧ (6*(5419-v)+1).Prime :=
  ⟨12, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5420 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5420 ∧ 2*v < 5420 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5420-u)-1).Prime ∧ (6*(5420-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5420-v)-1).Prime ∧ (6*(5420-v)+1).Prime :=
  ⟨18, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5421 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5421 ∧ 2*v < 5421 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5421-u)-1).Prime ∧ (6*(5421-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5421-v)-1).Prime ∧ (6*(5421-v)+1).Prime :=
  ⟨38, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5422 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5422 ∧ 2*v < 5422 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5422-u)-1).Prime ∧ (6*(5422-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5422-v)-1).Prime ∧ (6*(5422-v)+1).Prime :=
  ⟨135, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5423 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5423 ∧ 2*v < 5423 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5423-u)-1).Prime ∧ (6*(5423-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5423-v)-1).Prime ∧ (6*(5423-v)+1).Prime :=
  ⟨1, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5424 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5424 ∧ 2*v < 5424 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5424-u)-1).Prime ∧ (6*(5424-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5424-v)-1).Prime ∧ (6*(5424-v)+1).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5425 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5425 ∧ 2*v < 5425 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5425-u)-1).Prime ∧ (6*(5425-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5425-v)-1).Prime ∧ (6*(5425-v)+1).Prime :=
  ⟨3, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5426 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5426 ∧ 2*v < 5426 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5426-u)-1).Prime ∧ (6*(5426-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5426-v)-1).Prime ∧ (6*(5426-v)+1).Prime :=
  ⟨138, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5427 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5427 ∧ 2*v < 5427 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5427-u)-1).Prime ∧ (6*(5427-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5427-v)-1).Prime ∧ (6*(5427-v)+1).Prime :=
  ⟨5, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5428 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5428 ∧ 2*v < 5428 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5428-u)-1).Prime ∧ (6*(5428-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5428-v)-1).Prime ∧ (6*(5428-v)+1).Prime :=
  ⟨1, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5429 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5429 ∧ 2*v < 5429 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5429-u)-1).Prime ∧ (6*(5429-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5429-v)-1).Prime ∧ (6*(5429-v)+1).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5430 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5430 ∧ 2*v < 5430 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5430-u)-1).Prime ∧ (6*(5430-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5430-v)-1).Prime ∧ (6*(5430-v)+1).Prime :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5431 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5431 ∧ 2*v < 5431 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5431-u)-1).Prime ∧ (6*(5431-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5431-v)-1).Prime ∧ (6*(5431-v)+1).Prime :=
  ⟨143, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5432 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5432 ∧ 2*v < 5432 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5432-u)-1).Prime ∧ (6*(5432-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5432-v)-1).Prime ∧ (6*(5432-v)+1).Prime :=
  ⟨5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5433 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5433 ∧ 2*v < 5433 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5433-u)-1).Prime ∧ (6*(5433-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5433-v)-1).Prime ∧ (6*(5433-v)+1).Prime :=
  ⟨38, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5434 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5434 ∧ 2*v < 5434 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5434-u)-1).Prime ∧ (6*(5434-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5434-v)-1).Prime ∧ (6*(5434-v)+1).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5435 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5435 ∧ 2*v < 5435 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5435-u)-1).Prime ∧ (6*(5435-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5435-v)-1).Prime ∧ (6*(5435-v)+1).Prime :=
  ⟨33, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5436 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5436 ∧ 2*v < 5436 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5436-u)-1).Prime ∧ (6*(5436-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5436-v)-1).Prime ∧ (6*(5436-v)+1).Prime :=
  ⟨1, 723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5437 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5437 ∧ 2*v < 5437 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5437-u)-1).Prime ∧ (6*(5437-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5437-v)-1).Prime ∧ (6*(5437-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5438 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5438 ∧ 2*v < 5438 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5438-u)-1).Prime ∧ (6*(5438-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5438-v)-1).Prime ∧ (6*(5438-v)+1).Prime :=
  ⟨3, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5439 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 5439 ∧ 2*v < 5439 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(5439-u)-1).Prime ∧ (6*(5439-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(5439-v)-1).Prime ∧ (6*(5439-v)+1).Prime :=
  ⟨12, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_5290_5314 (m : ℕ) (hlo : 5290 ≤ m) (hhi : m ≤ 5314) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5290
  · exact exists_5291
  · exact exists_5292
  · exact exists_5293
  · exact exists_5294
  · exact exists_5295
  · exact exists_5296
  · exact exists_5297
  · exact exists_5298
  · exact exists_5299
  · exact exists_5300
  · exact exists_5301
  · exact exists_5302
  · exact exists_5303
  · exact exists_5304
  · exact exists_5305
  · exact exists_5306
  · exact exists_5307
  · exact exists_5308
  · exact exists_5309
  · exact exists_5310
  · exact exists_5311
  · exact exists_5312
  · exact exists_5313
  · exact exists_5314
private theorem block_5315_5339 (m : ℕ) (hlo : 5315 ≤ m) (hhi : m ≤ 5339) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5315
  · exact exists_5316
  · exact exists_5317
  · exact exists_5318
  · exact exists_5319
  · exact exists_5320
  · exact exists_5321
  · exact exists_5322
  · exact exists_5323
  · exact exists_5324
  · exact exists_5325
  · exact exists_5326
  · exact exists_5327
  · exact exists_5328
  · exact exists_5329
  · exact exists_5330
  · exact exists_5331
  · exact exists_5332
  · exact exists_5333
  · exact exists_5334
  · exact exists_5335
  · exact exists_5336
  · exact exists_5337
  · exact exists_5338
  · exact exists_5339
private theorem block_5340_5364 (m : ℕ) (hlo : 5340 ≤ m) (hhi : m ≤ 5364) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5340
  · exact exists_5341
  · exact exists_5342
  · exact exists_5343
  · exact exists_5344
  · exact exists_5345
  · exact exists_5346
  · exact exists_5347
  · exact exists_5348
  · exact exists_5349
  · exact exists_5350
  · exact exists_5351
  · exact exists_5352
  · exact exists_5353
  · exact exists_5354
  · exact exists_5355
  · exact exists_5356
  · exact exists_5357
  · exact exists_5358
  · exact exists_5359
  · exact exists_5360
  · exact exists_5361
  · exact exists_5362
  · exact exists_5363
  · exact exists_5364
private theorem block_5365_5389 (m : ℕ) (hlo : 5365 ≤ m) (hhi : m ≤ 5389) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5365
  · exact exists_5366
  · exact exists_5367
  · exact exists_5368
  · exact exists_5369
  · exact exists_5370
  · exact exists_5371
  · exact exists_5372
  · exact exists_5373
  · exact exists_5374
  · exact exists_5375
  · exact exists_5376
  · exact exists_5377
  · exact exists_5378
  · exact exists_5379
  · exact exists_5380
  · exact exists_5381
  · exact exists_5382
  · exact exists_5383
  · exact exists_5384
  · exact exists_5385
  · exact exists_5386
  · exact exists_5387
  · exact exists_5388
  · exact exists_5389
private theorem block_5390_5414 (m : ℕ) (hlo : 5390 ≤ m) (hhi : m ≤ 5414) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5390
  · exact exists_5391
  · exact exists_5392
  · exact exists_5393
  · exact exists_5394
  · exact exists_5395
  · exact exists_5396
  · exact exists_5397
  · exact exists_5398
  · exact exists_5399
  · exact exists_5400
  · exact exists_5401
  · exact exists_5402
  · exact exists_5403
  · exact exists_5404
  · exact exists_5405
  · exact exists_5406
  · exact exists_5407
  · exact exists_5408
  · exact exists_5409
  · exact exists_5410
  · exact exists_5411
  · exact exists_5412
  · exact exists_5413
  · exact exists_5414
private theorem block_5415_5439 (m : ℕ) (hlo : 5415 ≤ m) (hhi : m ≤ 5439) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_5415
  · exact exists_5416
  · exact exists_5417
  · exact exists_5418
  · exact exists_5419
  · exact exists_5420
  · exact exists_5421
  · exact exists_5422
  · exact exists_5423
  · exact exists_5424
  · exact exists_5425
  · exact exists_5426
  · exact exists_5427
  · exact exists_5428
  · exact exists_5429
  · exact exists_5430
  · exact exists_5431
  · exact exists_5432
  · exact exists_5433
  · exact exists_5434
  · exact exists_5435
  · exact exists_5436
  · exact exists_5437
  · exact exists_5438
  · exact exists_5439

private theorem of_range (m : ℕ) (hlo : 5290 ≤ m) (hN : m ≤ 5439) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  rcases Nat.lt_or_ge m 5315 with h5315 | h5315
  · exact block_5290_5314 m hlo (Nat.lt_succ_iff.mp h5315)
  rcases Nat.lt_or_ge m 5340 with h5340 | h5340
  · exact block_5315_5339 m h5315 (Nat.lt_succ_iff.mp h5340)
  rcases Nat.lt_or_ge m 5365 with h5365 | h5365
  · exact block_5340_5364 m h5340 (Nat.lt_succ_iff.mp h5365)
  rcases Nat.lt_or_ge m 5390 with h5390 | h5390
  · exact block_5365_5389 m h5365 (Nat.lt_succ_iff.mp h5390)
  rcases Nat.lt_or_ge m 5415 with h5415 | h5415
  · exact block_5390_5414 m h5390 (Nat.lt_succ_iff.mp h5415)
  exact block_5415_5439 m h5415 hN

def H1 : Prop := ∀ m : ℕ, 5289 < m → m ≤ 5439 → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

def H2 : Prop := ∀ m : ℕ, 5439 < m → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 5290 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 5439
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a175931_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
