import UltimateL_WoodinGHGuardedFlip
import UltimateL_WoodinGHPoolGuard
import UltimateL_WoodinGHPoolRead

/-! A weakly homogeneous tree with an internally countable pool
suffices for an everywhere coherent presentation. Encode a tower
by a real, test compatibility on finite words, and project the
joint-completeness test along that closed relation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {w R θ P Q H I T D L F N x y s t n m i U V X : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (idx : Fseq_space_d J w w I)

set_predicate GhCountedPool / ghCountedPool_m (w D) in M :=
  ⟪∃ L, Fn0_d(D,w,L) ∧ ∀ U V k, rd_entry0_sat_l(U,k,L) →
    rd_entry0_sat_l(V,k,L) → GhEqual(U,V)⟫

set_option maxHeartbeats 1200000 in
set_predicate GhWeakHom / ghWeakHom_m (w θ A) in M using J, Z.1 :=
  ⟪∃ P ∈ θ, ∃ Q H T D, Formula.satisfies_isCartesianProduct_iff(Q,w,P) ∧
    fseq_space_sat_l(w,Q,H) ∧ Tree_d(H,T) ∧ GhCountedPool(w,D) ∧
    ∀ x, Fn0_d(w,w,x) →
      (tp_projection_sat_l(w,w,Q,H,T,x) ↔ x ∈ A) ∧
      (x ∈ A → ∃ N, GhPoolTower(w,P,Q,T,D,x,N))⟫

variable {A : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)

include dc real ad th in
set_option maxHeartbeats 2200000 in
theorem gh_weak_to_strong (sub : M.MemberSubset A R) (weak : GhWeakHom Z w θ A) :
    GhPresented Z w R θ A := by
  by_cases ne : ∃ a, M.mem a A
  case neg => exact gh_presented_empty Z real ad dc th fun a h => ne ⟨a,h⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨P,pt,Q,H,T,D,pair,space,_,⟨L,lf,unique⟩,test⟩ := weak
  have inj : M.IsSetInjectionFromTo J L D w := ⟨fn0_function_l K lf,unique⟩
  obtain ⟨I,index⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨N,nf,good,_⟩ := (test a (fn0_of_function_l K ((real.2 a).mp (sub a ha)))).2 ha
  obtain ⟨F,ff,rows,read⟩ := gh_decode_table Z real.1 index inj nf good
  obtain ⟨Y,hom,law⟩ := gh_guarded_flip Z real ad dc th pt index ff rows
  obtain ⟨B,b⟩ := gh_pool_guard Z w P Q T F I
  refine (gh_plain_project Z real ad dc th hom sub (J₀ := B) ?_).1
  intro x xf
  constructor
  · intro xa
    obtain ⟨N',nf',g,coh,sec,joint⟩ := (test x xf).2 xa
    obtain ⟨y,yf,atY⟩ := gh_encode_tower Z real.1 inj nf' g ff read
    have hit := gh_guard_pair Z index b xf yf atY coh sec
    exact ⟨y,yf,hit,(law y yf (fun _ h => gh_guard_coherent Z real.1 b xf yf hit h)).mpr
      ⟨N',atY,joint⟩⟩
  · rintro ⟨y,yf,hit,mem⟩
    obtain ⟨N',atY,joint⟩ := (law y yf (fun _ h => gh_guard_coherent Z real.1 b xf yf hit h)).mp mem
    exact (test x xf).1.mp (gh_section_branch Z real.1 dc pair space xf
      (gh_guard_sections Z real.1 b xf yf hit atY) joint)

set_option maxHeartbeats 2600000 in
set_predicate GhWeakToStrong / ghWeakToStrong_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ A, A ⊆ R → GhWeakHom(w,θ,A) → GhPresented(w,R,θ,A) ∧ GhRawHom(w,θ,A)⟫

noncomputable def ghWeakToStrongSentence : Sentence :=
  Sentence.ofFormula ghWeakToStrong_m ghWeakToStrong_m_freeClosed

set_option maxHeartbeats 1600000 in
theorem gh_weak_to_strong_derivation : Derives ZFAD ghWeakToStrongSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghWeakToStrong_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th A sub weak
  have h := gh_weak_to_strong Z dc real ad th sub weak
  exact ⟨h,gh_denormalize Z real ad dc th h⟩

#print axioms gh_weak_to_strong
#print axioms gh_weak_to_strong_derivation
end UltimateL.Intro.RankMarker
