import UltimateL_WoodinGHHfMatrix

/-! Equality of row numbers determines all edges. Internal foundation on
the first transitive range then forces equality at every position. -/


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

open Pmax
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}

variable (num : Gs_index_d w T E) (left : GhHfRun w T E B o s l f)
    (right : GhHfRun w T E B o s l g)

include num left right in
theorem gh_hf_edge (ix : Rd_entry_d i x f) (iy : Rd_entry_d i y g)
    (ju : Rd_entry_d j u f) (jv : Rd_entry_d j v g) :
    M.mem u x ↔ M.mem v y := by
  obtain ⟨il,xb⟩ := left.2.1.bound_l ix
  obtain ⟨jl,ub⟩ := left.2.1.bound_l ju
  obtain ⟨p,pw,ip⟩ := left.1.2.1 i il
  obtain ⟨r,rt,rp,h⟩ := (left.2.2 i il x xb ix).2 p pw ip
  obtain ⟨t,tt,tp,k⟩ := (right.2.2 i il y (right.2.1.bound_l iy).2 iy).2 p pw ip
  have eq := num.2 r rt t tt p pw rp tp
  subst t
  exact (h j jl u ub ju).trans (k j jl v (right.2.1.bound_l jv).2 jv).symm

include Z num left right in
set_option maxHeartbeats 1300000 in
theorem gh_hf_agree (ix : Rd_entry_d i x f) : Rd_entry_d i x g := by
  obtainₛ Q,bad := ⟪y ∈ B | ∃ j ∈ l, rd_entry0_sat_l(j,y,f) ∧ ¬ rd_entry0_sat_l(j,y,g)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨il,xb⟩ := left.2.1.bound_l ix
  obtain ⟨u,uq,mn⟩ := KP.mem_minimal_exists_d K ⟨x,(bad x).mpr ⟨xb,i,il,ix,no⟩⟩
  obtain ⟨ub,k,kl,ku,miss⟩ := (bad u).mp uq
  obtain ⟨v,vb,kv⟩ := right.2.1.2.1 k kl
  have prior (j a) (au : M.mem a u) (ja : Rd_entry_d j a f) : Rd_entry_d j a g :=
    Classical.byContradiction fun h => mn a ((bad a).mpr
      ⟨(left.2.1.bound_l ja).2,j,(left.2.1.bound_l ja).1,ja,h⟩) au
  apply miss
  have eq : u = v := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zu
      obtain ⟨j,_,jz⟩ := (left.2.2 k kl u ub ku).1 z zu
      exact (gh_hf_edge num left right ku kv jz (prior j z zu jz)).mp zu
    intro zv
    obtain ⟨j,jl,jz⟩ := (right.2.2 k kl v vb kv).1 z zv
    obtain ⟨a,_,ja⟩ := left.2.1.2.1 j jl
    have au := (gh_hf_edge num left right ku kv ja jz).mpr zv
    exact (fn0_function_l K right.2.1).1.2 j a z (prior j a au ja) jz ▸ au
  exact eq.symm ▸ kv

#print axioms gh_hf_edge
#print axioms gh_hf_agree
end UltimateL.Intro.RankMarker
