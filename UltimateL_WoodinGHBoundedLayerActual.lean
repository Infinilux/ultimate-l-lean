import UltimateL_WoodinGHBoundedLayerIndex

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)

include Z real idx xr hard in
set_option maxHeartbeats 1450000 in
/-- Single complete internal rank table for *all* real subsets in every
true Jensen level from ζ through the high tail. The table itself need
not belong to the level being certified. -/
theorem gh_layer_index_tail (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ P H, M.mem P U ∧ M.mem H U ∧
      ∀ j L, M.mem ζ j → M.mem j β → M.IsLimitOrdinal j → Ja_d S j L →
        GhLayerIndex (M:=M) w R L P ζ H := by
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have copy := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,_,V,ν,W,rw,ez,cut⟩,zb,_⟩ := copy
  have rs : M.mem R S := by
    obtain ⟨p,pr,tr,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have high : ¬ M.SuccessorOf α w := by
    intro bad
    have wt := sw.predecessor_mem
    rcases (bad τ).mp st.predecessor_mem with tw|eq
    · exact KP.mem_irrefl_d K w ((real.1.isOrdinal K).transitive τ tw w wt)
    · exact KP.mem_irrefl_d K w ((eq w).mp wt)
  obtain ⟨P,pu,pow⟩ := gh_sliding_power Z real seed lev su ready xr frame high
  have zn := (rw.2.2.1.bound_l ez).2
  obtain ⟨H,hu,rank⟩ := gh_sliding_ranks Z real seed lev su ready pu pow rw zn cut zb
  obtain ⟨Q,jq⟩ := ja_value_exists_l S P₀ ζ
  have oz := lev.1.mem zb
  have agree := gh_sliding_spill_real_sets Z real idx xr hard (show Ja_d S ζ Q from ⟨oz,jq⟩)
  refine ⟨P,H,pu,hu,?_⟩
  intro j L zj jb lim jl
  have sub Y (yp : M.mem Y P) := (rw.1 Y).mpr ((pow Y).mp yp).2
  have ext i (iz : M.mem i ζ) := rw.2.1.transitive ζ zn i iz
  apply gh_layer_index_complete Z real lim (lim.1.transitive ζ zj w wz)
    seed.transitive jl (ja_seed_l S P₀ jl.2 R rs)
  refine ⟨?_,oz,?_,?_,?_⟩
  · intro B
    rw [pow B]
    exact ⟨fun ⟨bu,br⟩ => ⟨ja_mono_l S P₀ (lim.1.transitive ζ zj) jq jl.2
      B ((agree B br).mp bu),br⟩,
      fun ⟨bl,br⟩ => ⟨ja_mono_l S P₀ (lev.1.transitive j jb) jl.2 lev.2 B bl,br⟩⟩
  · intro B bp
    obtain ⟨i,_,bi⟩ := rw.2.2.1.2.1 B (sub B bp)
    have iz := (cut B i bi).mp ((pow B).mp bp).1
    exact ⟨i,iz,(rank i iz B bp).mpr bi⟩
  · intro i iz
    obtain ⟨B,bv,bi⟩ := rw.2.2.2.1 i (ext i iz)
    have bp := (pow B).mpr ⟨(cut B i bi).mpr iz,(rw.1 B).mp bv⟩
    exact ⟨B,bp,(rank i iz B bp).mpr bi⟩
  · intro A B i j ap bp iz jz ai bj
    exact rw.2.2.2.2 A (sub A ap) B (sub B bp) i (ext i iz) j (ext j jz)
      ((rank i iz A ap).mp ai) ((rank j jz B bp).mp bj)

include Z real idx dc ad xr hard in
set_option maxHeartbeats 1100000 in
/-- In the lowest high case the original q, the original x, the true
decoding level, and a certificate of its *entire* real part coexist as
elements of U. No power set or index hypothesis is added. -/
theorem gh_layer_index_actual (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ j L P H, M.mem ζ j ∧ M.mem j β ∧ M.IsLimitOrdinal j ∧ Ja_d S j L ∧
      M.mem j U ∧ M.mem L U ∧ M.mem P U ∧ M.mem H U ∧ M.mem q ζ ∧
      GhCutFrame Z L w q x α X D ∧ GhFixedHit (M:=M) L q x ∧
      GhLayerIndex (M:=M) w R L P ζ H := by
  obtain ⟨P,H,pu,hu,all⟩ := gh_layer_index_tail Z real idx xr hard frame sw st
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have copy := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_⟩,zb,_⟩ := copy
  have wb := lev.1.transitive ζ zb w wz
  obtain ⟨i,_,zi,ib,li⟩ := gh_spill_plus_omega Z real.1 seed.transitive lev su ready wb zb
  obtain ⟨j,_,ij,jb,lj⟩ := gh_spill_plus_omega Z real.1 seed.transitive lev su ready wb ib
  obtain ⟨L,jl⟩ := ja_value_exists_l S P₀ j
  have up : Ja_d S j L := ⟨lj.1,jl⟩
  have zj := lj.1.transitive i ij ζ zi
  obtain ⟨qz,_,_,fr,hit,_⟩ := gh_sliding_spill_gap Z real idx dc ad xr hard
    frame sw st zi ij jb li lj up
  exact ⟨j,L,P,H,zj,jb,lj,up,ja_ordinal_subset_l P₀ seed.transitive lev.1 lev.2 j jb,
    ja_mem_l S P₀ jb jl lev.2,pu,hu,qz,fr,hit,all j L zj jb lj up⟩

#print axioms gh_layer_index_tail
#print axioms gh_layer_index_actual
end UltimateL.Intro.RankMarker
