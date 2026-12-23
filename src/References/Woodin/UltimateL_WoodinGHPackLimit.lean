import UltimateL_WoodinGHPackPrevious

/-! At the successor of a limit, every row is a subset of the predecessor
rank. Pairing elements of that rank with natural numbers stays in it,
so the entire membership code is an element of the successor rank. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D L P W V β f g y u l m d : M.Domain}

include Z in
theorem gh_pack_limit_code (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (xy : M.mem X Y) (rank : Vr_d Y α X)
    (suc : M.SuccessorOf α β) (lim : M.IsLimitOrdinal β) (wb : M.MemberSubset w β)
    (hy : M.mem H Y) (code : ∀ p, M.mem p H ↔ GhPackEntry (M:=M) w X f p) : M.mem H X := by
  obtain ⟨V,vx,rv,read⟩ := gh_pack_previous Z ty ry xy rank suc
  have vy := ty X xy V vx
  apply (read H hy).mpr
  intro p ph
  obtain ⟨i,iw,v,_,pair,y,yx,_,vy'⟩ := (code p).mp ph
  have iv := rv.ordinal_subset_l Z ty vy i (wb i iw)
  exact rv.kpair_mem_l Z ty vy lim iv ((read y (ty X xy y yx)).mp yx v vy') (ty H hy p ph) pair

include real wk reg seed ju in
theorem gh_pack_level (xu : M.mem X U) :
    ∃ b L, M.IsLimitOrdinal b ∧ Ja_d (M:=M) S b L ∧
      M.mem L U ∧ M.mem w L ∧ M.mem X L := by
  have tr := seed.transitive
  obtain ⟨i,ik,V,jv,xv⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 X).mp xu
  obtain ⟨d,dk,id',wd,_,_,_,_,_⟩ := gh_club_larger Z real.1 wk reg tr ik wk
  obtain ⟨b,_,lim,db,bk,_⟩ := ZF.oa_omega_bound_l Z J real.1 reg.isLimitOrdinal reg wk dk
  obtain ⟨L,jl⟩ := ja_value_exists_l S P₀ b
  have sub := lim.1.transitive d db
  exact ⟨b,L,lim,⟨lim.1,jl⟩,ja_mem_l S P₀ bk jl ju.2,
    ja_ordinal_subset_l P₀ tr lim.1 jl w (sub w wd),
    ja_mono_l S P₀ (lim.1.transitive i (sub i id')) jv jl X xv⟩

#print axioms gh_pack_limit_code
#print axioms gh_pack_level
end UltimateL.Intro.RankMarker
