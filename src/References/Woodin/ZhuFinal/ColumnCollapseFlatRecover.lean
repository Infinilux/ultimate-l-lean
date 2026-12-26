import ColumnCollapseFlatten
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

/-- Reals coded by a flat enumeration recover literally under a full
inner map, even if the outer model has other new reals. -/
theorem vp_flatten_full_recover {w NP r R : N.Domain} (digits : Npair_d I w NP)
    (real : Baire_d I w R) (rf : Fn0_d w w r)
    {D g : M.Domain} (gf : Fn0_d (e.map w) D g)
    (reals : ∀h,M.mem h D→Fn0_d (e.map w) (e.map w) h)
    (read : ∀i j k v h,M.mem i (e.map w)→M.mem j (e.map w)→Np_d J (e.map NP) i j k→
      Rd_entry_d i h g→(Rd_entry_d k v (e.map r)↔Rd_entry_d j v h)) :
    ∃g₀,N.IsSetFunctionFromTo I g₀ w R∧e.map g₀=g := by
  obtain ⟨g₀,gf₀,gr⟩ := vp_flat_family_reconstruct W digits real rf
  have entry a b F := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1 a b F
  have g' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full gf₀
  have point i (iw : N.mem i w) : ∃h,Rd_entry_d i h g₀∧Rd_entry_d (e.map i) (e.map h) g := by
    obtain ⟨h,ih⟩ := (gf₀.2.1 i).mp iw
    obtain ⟨y,yD,iy⟩ := gf.2.1 (e.map i) (e.mem.mpr iw)
    have code := (gr i iw h).mp ih
    have hfn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full (fn0_function_l K code.1)
    have eq : e.map h=y := by
      apply (fn0_of_function_l K' hfn).ext_l Z.1 (reals y yD)
      intro j jw
      obtain ⟨j₀,jw₀,rfl⟩ := (e.full w j).mp jw
      obtain ⟨v,vw,jv⟩ := code.1.2.1 j₀ jw₀
      obtain ⟨k,⟨p,pc,pk⟩,kv⟩ := (code.2 j₀ jw₀ v vw).mp jv
      have np : Np_d J (e.map NP) (e.map i) (e.map j₀) (e.map k) :=
        ⟨e.map p,image_kpair_l e.map e.full pc,(entry p k NP).mp pk⟩
      have yv := (read (e.map i) (e.map j₀) (e.map k) (e.map v) y (e.mem.mpr iw) (e.mem.mpr jw₀) np iy).mp
        ((entry k v r).mp kv)
      exact ⟨e.map v,(entry j₀ v h).mp jv,yv⟩
    exact ⟨h,ih,eq.symm ▸ iy⟩
  have both {i : M.Domain} (iw : M.mem i (e.map w)) : ∃v,Rd_entry_d i v (e.map g₀)∧Rd_entry_d i v g := by
    obtain ⟨i₀,iw₀,rfl⟩ := (e.full w i).mp iw
    obtain ⟨h,ih,hg⟩ := point i₀ iw₀
    exact ⟨e.map h,(entry i₀ h g₀).mp ih,hg⟩
  refine ⟨g₀,gf₀,?_⟩
  exact Z.1.eq_of_same_members (e.map g₀) g fun p=>by
    constructor
    · intro pg
      obtain ⟨i,v,pair⟩ := g'.1.1 p pg
      have iv : Rd_entry_d i v (e.map g₀) := ⟨p,pair,pg⟩
      obtain ⟨u,iu,ig⟩ := both (g'.input_mem_of_pairMember iv)
      have eq := g'.1.2 i v u iv iu
      obtain ⟨q,qp,qg⟩ := eq.symm ▸ ig
      exact kpair_unique_l M Z.1 qp pair ▸ qg
    · intro pg
      obtain ⟨i,iw,v,vD,pair⟩ := gf.1 p pg
      have iv : Rd_entry_d i v g := ⟨p,pair,pg⟩
      obtain ⟨u,iu,ig⟩ := both iw
      have eq := (fn0_function_l K' gf).1.2 i v u iv ig
      obtain ⟨q,qp,qg⟩ := eq.symm ▸ iu
      exact kpair_unique_l M Z.1 qp pair ▸ qg

#print axioms vp_flatten_full_recover
end UltimateL.RouteCol

