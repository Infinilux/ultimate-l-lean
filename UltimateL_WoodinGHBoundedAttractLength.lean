import UltimateL_WoodinGHBoundedAttractWellFounded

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


variable {l c η V : M.Domain}

include Z in
set_option maxHeartbeats 1100000 in
/-- Non-linearity is harmless. Even if an immediate predecessor skips
some intermediate ordinal, no ordinal is skipped by the entire range. -/
theorem gh_attract_range (rud : Rd_closed_d U) (fu : M.mem F U) (oz : M.IsOrdinal ζ)
    (bz : M.mem b ζ) (ff : M.IsSetFunctionFromTo J F R b)
    (rk : GhAttractRank (M:=M) R W F) :
    ∃ η, M.mem η U ∧ M.mem η ζ ∧ M.IsOrdinal η ∧ M.IsSetFunctionFromTo J F R η ∧
      M.IsSetSurjectiveOnto J F R η := by
  obtain ⟨η,eu,range⟩ := rud.exists_l K .range fu fu fu
  have hit y : M.mem y η ↔ ∃ u, Rd_entry_d u y F := range y
  have sub : M.MemberSubset η b := by
    intro y ye
    obtain ⟨u,uy⟩ := (hit y).mp ye
    exact ff.output_mem_of_pairMember uy
  have ob := oz.mem bz
  have oe : M.IsOrdinal η := by
    apply ob.of_transitive_subset sub
    intro i ie j ji
    have jb := ob.transitive _ (sub i ie) _ ji
    obtainₛ P,cut := ⟪k ∈ η | ¬ k ∈ j⟫
    have nij : ¬ M.mem i j := fun ij => KP.mem_irrefl_d K j ((ob.mem jb).transitive _ ij _ ji)
    obtain ⟨k,kp,first⟩ := KP.mem_minimal_exists_d K ⟨i,(cut i).mpr ⟨ie,nij⟩⟩
    obtain ⟨ke,nkj⟩ := (cut k).mp kp
    rcases ob.compare_eq_l Z.1 jb (sub _ ke) with eq|jk|kj
    · exact eq.symm ▸ ke
    · obtain ⟨u,uk⟩ := (hit k).mp ke
      obtain ⟨v,vr,vu,t,vt,ntj⟩ := (rk u k (ff.input_mem_of_pairMember uk) uk).2 j jk
      obtain ⟨s,sk,vs⟩ := (rk u k (ff.input_mem_of_pairMember uk) uk).1 v vr vu
      obtain rfl := ff.1.2 v _ _ vt vs
      exact (first t ((cut t).mpr ⟨(hit t).mpr ⟨v,vt⟩,ntj⟩) sk).elim
    · exact (nkj kj).elim
  have ez : M.mem η ζ := by
    rcases KP.ordinal_trichotomy_l K oe ob with eq|lt|gt
    · exact eq.symm ▸ bz
    · exact oz.transitive b bz η lt
    · exact (KP.mem_irrefl_d K b (sub b gt)).elim
  refine ⟨η,eu,ez,oe,⟨ff.1,ff.2.1,?_⟩,?_⟩
  · intro u ur
    obtain ⟨i,_,ui⟩ := ff.2.2 u ur
    exact ⟨i,(hit i).mpr ⟨u,ui⟩,ui⟩
  intro i ie
  obtain ⟨u,ui⟩ := (hit i).mp ie
  exact ⟨u,ff.input_mem_of_pairMember ui,ui⟩

include Z in
set_option maxHeartbeats 1300000 in
/-- Every internally well-founded relation on the actual real space in
the original carrier has an actual rank table in that carrier, onto an
ordinal strictly below the omitted Wadge degree ζ. No order structure,
given ordinal map, Choice, or external well-foundedness is required. -/
theorem gh_attract_wellfounded
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) (wu : M.mem W U)
    (wf : Wf_rel_d (M:=M) R W) :
    ∃ η F, M.mem η U ∧ M.mem F U ∧ M.mem η ζ ∧ M.IsOrdinal η ∧
      M.IsSetFunctionFromTo J F R η ∧ M.IsSetSurjectiveOnto J F R η ∧
      GhAttractRank (M:=M) R W F := by
  have copy := hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,cf,_⟩,zb,_⟩ := copy
  obtain ⟨_,⟨lz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have ru : M.mem R U := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tu S su R (tr p ps R ((pr R).mpr (.inr rfl)))
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨V,vu,diag⟩ := gh_attract_diagonal Z lim tr lev ru
  obtain ⟨G,b,gu,bz,rows,bnd⟩ := gh_attract_bound Z real idx xr hard wu vu
  have bu := ((ht b).mp (lim.1.transitive ζ zb b bz)).1
  obtain ⟨F,fu,ff,rk⟩ := gh_attract_trim Z rud ru bu gu lz.1 bz rows bnd diag wf
  obtain ⟨η,eu,ez,oe,fn,onto⟩ := gh_attract_range Z rud fu lz.1 bz ff rk
  exact ⟨η,F,eu,fu,ez,oe,fn,onto,rk⟩

#print axioms gh_attract_range
#print axioms gh_attract_wellfounded
end UltimateL.Intro.RankMarker
