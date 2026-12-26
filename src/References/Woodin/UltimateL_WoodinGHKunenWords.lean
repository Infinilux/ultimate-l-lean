import UltimateL_WoodinGHKunenTransport
import UltimateL_WoodinGHReflectingRanks
import UltimateL_WoodinHODMeasureCoherence

/-! Kunen's theorem on the actual spaces of finite words used
in measured trees. The index n is internal. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable {ω R θ n P X U : M.Domain} (real : Baire_d J ω R)
    (th : Theta J R θ) (pt : M.mem P θ) (nw : M.mem n ω) (words : Rq_words_d (M := M) n P X)

include real th pt nw words in
theorem gh_word_numbering : Od_d X ∧ ∃ κ f, M.mem κ θ ∧ Od_d f ∧ M.IsSetInjectionFromTo J f X κ := by
  let e := ghHodIncl Z
  obtain ⟨w,hw⟩ := ZF.exists_omega W
  have eq : ω = e.map w := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hw)
  have wt : M.mem ω θ := by
    obtain ⟨κ,_,_,wk,kt,_⟩ := gh_reflecting_ranks Z real th pt P
    exact th.1.transitive κ kt ω wk
  let p : H.Domain := ⟨P,hod_ordinal_l Z (th.1.mem pt)⟩
  let t : H.Domain := ⟨θ,hod_ordinal_l Z th.1⟩
  have ot := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a := t)).mpr th.1
  have wh : H.mem w t := (image_member_l e.map e.inj e.full).mp (eq ▸ wt)
  obtain ⟨k,kt,inf,pk,_⟩ := ZF.common_cardinal_l I W ot wh (show H.mem p t from pt) wh
  let m : H.Domain := ⟨n,hod_ordinal_l Z ((real.1.isOrdinal K).mem nw)⟩
  have mw : H.mem m w := (image_member_l e.map e.inj e.full).mp (eq ▸ nw)
  obtain ⟨Y,low,up⟩ := hod_paired_finite_words Z (p := p) hw mw
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l I W hw p
  obtain ⟨a,ai⟩ := ZF.fseq_bound_l I W hw inf pk gs
  have sub : H.MemberSubset Y G := fun x h =>
    (gs x).mpr ⟨m,mw,fn0_function_l (ZF.modelsKP W) ((low x).mp h)⟩
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection W I sub
  obtain ⟨f,inj⟩ := ZF.exists_compositionInjection W I incl ai
  have same : X = Y.val := Z.1.eq_of_same_members X Y.val fun x => (words x).trans (up x).symm
  subst X
  exact ⟨hod_od_l Y.property,k.val,f.val,kt,hod_od_l f.property,
    image_injection_l e.map e.inj e.full inj⟩

include real th pt nw words in
theorem gh_kunen_words (ad : AD_d J) (dc : Dc_d J ω) (ultra : Maximal_d (ℳ := M) X U)
    (cc : FilterZF.Cc_d ω X U) : Od_d U := by
  obtain ⟨xo,κ,f,kt,fo,inj⟩ := gh_word_numbering Z real th pt nw words
  have fn := fn0_of_function_l K inj.1
  obtain ⟨V,push,uv⟩ := ed_push_measure_l Z ultra fn
  have vo := gh_kunen_od Z real uv (gh_push_cc Z push fn cc) ad dc th kt
  exact gh_push_od Z push real.1 xo fo vo inj ultra

set_predicate GhKunenWords / ghKunenWords_m () bound in M using Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P ∈ θ, ∀ n ∈ w, ∀ X V, Rq_words_d(n,P,X) →
      FilterZF.maximal_sat_d(X,V) → FilterZF.Cc_d(w,X,V) → Od_d(V)⟫

noncomputable def ghKunenWordsSentence : Sentence :=
  Sentence.ofFormula ghKunenWords_m ghKunenWords_m_freeClosed

theorem gh_kunen_words_derivation : Derives ZFAD ghKunenWordsSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghKunenWords_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th P pt n nw X U words ultra cc
  exact gh_kunen_words D real th pt nw words ad dc ultra cc


#print axioms gh_word_numbering
#print axioms gh_kunen_words
#print axioms gh_kunen_words_derivation
end UltimateL.Intro.RankMarker
