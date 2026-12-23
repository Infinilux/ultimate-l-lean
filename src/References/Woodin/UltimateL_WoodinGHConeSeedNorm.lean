import UltimateL_WoodinGHConeRankHits
import UltimateL_WoodinGHExitInaccessibleOrRoots
import UltimateL_WoodinGHMinimum

/-! Arbitrarily long strict cuts reducible (with either sign) to one B
yield a *single* norm in L(B, R). No coherent family of reductions is
assumed; even the ambient norms may vary with the requested lower rank. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1800000 in
theorem gh_cone_seed_norm {w R κ I B S : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I)
    (t : Seed (M:=M) B R S) (ok : M.IsOrdinal κ) (ne : ∃ z, M.mem z κ)
    (unbounded : ∀ i, M.mem i κ → ∃ η F o Y, M.IsOrdinal η ∧
      M.IsSetFunctionFromTo J F R η ∧ M.IsSetSurjectiveOnto J F R η ∧
      M.mem o η ∧ M.mem i o ∧ GhSignedReducible Z R I Y B ∧
      (∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
        (M.mem p Y ↔ GhCutLess (M:=M) η F o x y))) :
    ∃ G, La_d S G ∧ M.IsSetFunctionFromTo J G R κ ∧ M.IsSetSurjectiveOnto J G R κ := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let κ' : L.Domain := ⟨κ,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive ok⟩
  let r := t.real Z
  let b : L.Domain := ⟨B,t.contains_left Z⟩
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1).symm
  obtain ⟨z,zk⟩ := ne
  obtain ⟨z',zk',_⟩ := (e.full κ' _).mp zk
  obtain ⟨l,h,clock⟩ := gh_image_clock Z e (w:=v) (R:=r) real
  obtain ⟨Q,prod⟩ := gh_image_product Z k e r
  obtain ⟨P,resp⟩ := gh_image_responses Z k e (w:=v) (R:=r) real
  obtain ⟨d,d',_,_,tags⟩ := gh_image_tags Z e (w:=v) (R:=r) real
  obtain ⟨G,gf,read⟩ := gh_cone_rank_function W (R:=r) hv.1 zk' l h Q P b d
  have edges := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  refine ⟨e.map G,G.property,image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gf,?_⟩
  intro i ik
  obtain ⟨j,jk,rfl⟩ := (e.full κ' i).mp ik
  obtain ⟨η,F,o,Y,ord,fn,onto,oi,lt,red,cut⟩ := unbounded _ ik
  obtain ⟨c₀,s₀,cr₀,sr₀,cmp⟩ := gh_cone_rank_cut_code Z real idx clock prod resp tags.ar tags.br tags.ab red cut
  obtain ⟨c,cr,rfl⟩ := (e.full r _).mp cr₀
  obtain ⟨s,sr,rfl⟩ := (e.full r _).mp sr₀
  obtain ⟨p,pr,hit⟩ := gh_cone_rank_hit Z W e (i:=j) (B:=b) (d:=d) (Q:=Q) (P:=P) (h:=h) (l:=l) hv ord fn onto oi lt cr sr cmp
  exact ⟨e.map p,e.mem.mpr pr,(edges _ _ G).mp (read p j pr jk hit)⟩

#print axioms gh_cone_seed_norm
end UltimateL.Intro.RankMarker
