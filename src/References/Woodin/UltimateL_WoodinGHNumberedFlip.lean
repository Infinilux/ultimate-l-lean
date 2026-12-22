import UltimateL_WoodinGHFlipOperator

/-! An ordinal definable flip with a numbered codomain. In particular
the output of one application can serve as the next input. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

set_predicate GhTransform / ghTransform_m (w θ I X p T E) in M using Z, J, Z.1 :=
  ⟪p ∈ θ ∧ Od_d(T) ∧ (∃ Y, Fn0_d(X,Y,T)) ∧ GhNumbered(θ,E) ∧ GhOutputs(T,E) ∧
    ∀ F A, rd_entry0_sat_l(F,A,T) → Fn0_d(I,E,A) ∧ GhPresentation(w,p,I,A)⟫

include real ad dc th index in
theorem gh_transform {Y : M.Domain}
    (small : M.mem p θ) (tf : Fn0_d X Y T) (ot : Od_d T) (cover : GhPoolCover Z R X)
    (out : ∀ F A, Rd_entry_d F A T → GhPresentation (M := M) w p I A) :
    ∃ E, GhTransform Z w θ I X p T E := by
  obtain ⟨E,ne,eq⟩ := gh_outputs_numbered Z real ad dc th index tf out small ot cover
  refine ⟨E,small,ot,⟨Y,tf⟩,ne,eq,?_⟩
  intro F A fa
  have pres := out F A fa
  obtain ⟨U,af⟩ := pres.1
  have uses : GhUses (M := M) A E :=
    fun s V sv => (eq V).mpr ⟨F,A,s,fa,sv⟩
  refine ⟨⟨?_,?_,fun s _ V _ W _ => (fn0_function_l K af).1.2 s V W⟩,pres⟩
  · intro q qa
    obtain ⟨s,si,V,_,pair⟩ := af.1 q qa
    exact ⟨s,si,V,uses s V ⟨q,pair,qa⟩,pair⟩
  · intro s si
    obtain ⟨V,_,sv⟩ := af.2.1 s si
    exact ⟨V,uses s V sv,sv⟩

set_option maxHeartbeats 1800000 in
set_predicate GhNumberedFlip / ghNumberedFlip_m (w θ P I D) in M using Z, J, Z.1 :=
  ⟪∃ X p T E, Od_d(X) ∧ GhFamily(w,P,I,D,X) ∧ GhTransform(w,θ,I,X,p,T,E) ∧
    (∀ F A, rd_entry0_sat_l(F,A,T) → GhSupported(w,p,A) ∧ ∀ x, Fn0_d(w,w,x) →
      (GhAccept(w,p,A,x) ↔ ¬ GhAccept(w,P,F,x))) ∧
    ∀ F A G B s, rd_entry0_sat_l(F,A,T) → rd_entry0_sat_l(G,B,T) →
      GhAgrees(s,F,G) → GhAgrees(s,A,B)⟫

include real ad dc th pt index in
theorem gh_numbered_flip (num : GhNumbered Z θ D) : GhNumberedFlip Z w θ P I D := by
  have hw := real.1
  have oi := gh_words_od Z hw (od_ordinal_l Z (hw.isOrdinal K)) index
  obtain ⟨X,ox,fam⟩ := gh_family Z hw (th.1.mem pt) oi num.1
  obtain ⟨p,T,Y,small,tf,ot,op,loc⟩ := gh_flip_graph Z real ad dc th pt index num ox fam
  obtain ⟨E,tr⟩ := gh_transform Z real ad dc th index small tf ot
    (gh_family_cover Z real ad th index num fam) (fun F A fa => (op F A fa).1)
  exact ⟨X,p,T,E,ox,fam,tr,fun F A fa => (op F A fa).2,loc⟩

set_option maxHeartbeats 2100000 in
set_predicate GhNumberedClosure / ghNumberedClosure_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P ∈ θ, ∀ I D, fseq_space_sat_l(w,w,I) → GhNumbered(θ,D) → GhNumberedFlip(w,θ,P,I,D)⟫

noncomputable def ghNumberedClosureSentence : Sentence :=
  Sentence.ofFormula ghNumberedClosure_m ghNumberedClosure_m_freeClosed

set_option maxHeartbeats 1800000 in
theorem gh_numbered_flip_derivation : Derives ZFAD ghNumberedClosureSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghNumberedClosure_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th P pt I Y index num
  exact gh_numbered_flip D real ad dc th pt index num

#print axioms gh_transform
#print axioms gh_numbered_flip
#print axioms gh_numbered_flip_derivation
end UltimateL.Intro.RankMarker
