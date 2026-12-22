import UltimateL_WoodinHomStarUnion

/-! Start from an arbitrary derived-class witness, not a pointset
already known to be universally Baire in the full collapse. The
alphabet, product and word space can be taken literally from the
original ground; both trees themselves still come from the birth
stage. The two union predicates then give exact full signed sections. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ z, Gval_d M P U P G z (e.map z))

include eg in
/-- The reverse inclusion's initial data for any member of Hom*.
There is no assumption that its final interpretation is UB, and this
lemma itself does not claim UB under new large forcing. -/
theorem old_alphabet_of_hom_star (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ) {A : E.Domain}
    (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) :
    ∃ Ω Q F, M.IsOrdinal Ω ∧ M.IsCartesianProduct I Q w Ω ∧ Fseq_space_d I w Q F ∧
      ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C e, ∃ T S R₀ X : s.model.Domain,
        s.model.MemberSubset X R₀ ∧
        GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) R₀ X (s.j.map Ω) (s.j.map Q) (s.j.map F) T S ∧
        WilsonCoverBelow (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map δ)
          (s.j.map w) (s.j.map Q) (s.j.map F) T S ∧
        ∀ x, Fn0_d (e.map w) (e.map w) x →
          (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map T) x ↔ E.mem x A) ∧
          (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map S) x ↔ ¬ E.mem x A) := by
  obtain ⟨s,H,Y,L,T,S,R₀,X,ord,sub,gr,all,pos,neg⟩ := hom
  obtain ⟨Ω,oΩ,rfl⟩ := every_ordinal_old Z (Levy.poset Z s.low) s.gen s.j s.ground ord
  let W := ZFC.models_zf_l s.zfc
  obtain ⟨Q,q⟩ := ZF.exists_cartesianProduct Z I w Ω
  obtain ⟨F,f⟩ := ZF.fseq_space_exists_l I Z hw Q
  have q' := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) s.j.map s.j.inj s.j.full q
  have eq := W.1.eq_of_same_members _ _ (fun x => (gr.2.1 x).trans (q' x).symm)
  subst Y
  have f' := image_fseq_l Z W s.j.map s.j.inj s.j.full hw gr.1.1 f
  have ef := W.1.eq_of_same_members _ _ (fun x => (gr.2.2.1 x).trans (f' x).symm)
  subst L
  refine ⟨Ω,Q,F,oΩ,q,f,s,T,S,R₀,X,sub,gr,fun B U small po =>
    force_cover_of_complement W po ((qComplements_iff ..).mp (all B U small po)),fun x fx => ?_⟩
  have pc := projection_union_iff hi g eg s hw wd reg sl q f gr.2.2.2.1 fx
  have nc := projection_union_iff hi g eg s hw wd reg sl q f gr.2.2.2.2.1 fx
  exact ⟨pc.symm.trans (pos x).symm,nc.symm.trans (neg x fx).symm⟩

#print axioms old_alphabet_of_hom_star
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
