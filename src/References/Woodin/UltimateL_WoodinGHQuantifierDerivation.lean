import UltimateL_WoodinGHUniversalOperator

/-! Uniform operations for both real quantifiers, over an arbitrary
OD closed relation. All three intermediate graphs are internal.
The schedule controls the final read, including the two extra flips. -/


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

variable {J₀ : M.Domain}

set_option maxHeartbeats 1600000 in
set_predicate GhExistsMap / ghExistsMap_m (w θ I P D J₀) in M using Z, Z.1, J :=
  ⟪∃ X p T E N, Od_d(X) ∧ GhFamily(w,P,I,D,X) ∧ GhTransform(w,θ,I,X,p,T,E) ∧
    Od_d(N) ∧ GhEnumeration(w,N) ∧ GhFiniteRead(w,N,T) ∧
    ∀ F W, rd_entry0_sat_l(F,W,T) → GhSupported(w,p,W) ∧ ∀ x, Fn0_d(w,w,x) →
      (GhAccept(w,p,W,x) ↔ ∃ y, Fn0_d(w,w,y) ∧ GhClosedPair(w,J₀,x,y) ∧ GhAccept(w,P,F,y))⟫

include real ad dc th pt index in
set_option maxHeartbeats 2400000 in
theorem gh_exists_map (num : GhNumbered Z θ D) (oj : Od_d J₀) :
    GhExistsMap Z w θ I P D J₀ := by
  obtain ⟨X,p,T,E,ox,fam,tr,flip,loc⟩ := gh_numbered_flip Z real ad dc th pt index num
  obtain ⟨Y,q,U,L,N,_,fam',tr',on',sch,fin,all⟩ :=
    gh_forall_map Z real ad dc th tr.1 index tr.2.2.2.1 oj
  have cover := gh_family_cover Z real ad th index num fam
  obtain ⟨B,V,cv,read⟩ := gh_compose Z real ad dc th index ox cover tr fam' tr'
  obtain ⟨X',r,T',E',_,fam'',tr'',flip',loc'⟩ :=
    gh_numbered_flip Z real ad dc th cv.1 index cv.2.2.2.1
  obtain ⟨C,H,ch,read'⟩ := gh_compose Z real ad dc th index ox cover cv fam'' tr''
  have localH := gh_postcompose_read Z index (gh_precompose_read loc fin read) loc' read'
    (fun _ _ fb => ⟨B,(cv.2.2.2.2.2 _ _ fb).1⟩)
    (fun _ _ ba => ⟨E',(tr''.2.2.2.2.2 _ _ ba).1⟩)
  refine ⟨X,r,H,C,N,ox,fam,ch,on',sch,localH,?_⟩
  intro F W fw
  obtain ⟨A,fa,aw⟩ := (read' F W).mp fw
  obtain ⟨G,fg,ga⟩ := (read F A).mp fa
  obtain ⟨supp,neg⟩ := flip' A W aw
  refine ⟨supp,fun x xf => (neg x xf).trans ⟨?_,?_⟩⟩
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    apply (all G A ga x xf).mpr
    exact fun y yf guard => ((flip F G fg).2 y yf).mpr fun fy => none ⟨y,yf,guard,fy⟩
  · rintro ⟨y,yf,guard,fy⟩ ax
    exact ((flip F G fg).2 y yf).mp ((all G A ga x xf).mp ax y yf guard) fy

set_option maxHeartbeats 2500000 in
set_predicate GhQuantifierClosure / ghQuantifierClosure_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P ∈ θ, ∀ I D B, fseq_space_sat_l(w,w,I) → GhNumbered(θ,D) → Od_d(B) →
      GhForallMap(w,θ,I,P,D,B) ∧ GhExistsMap(w,θ,I,P,D,B)⟫

noncomputable def ghQuantifierClosureSentence : Sentence :=
  Sentence.ofFormula ghQuantifierClosure_m ghQuantifierClosure_m_freeClosed

set_option maxHeartbeats 2200000 in
theorem gh_quantifier_derivation : Derives ZFAD ghQuantifierClosureSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghQuantifierClosure_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th P pt I Y B index num ob
  exact ⟨gh_forall_map D real ad dc th pt index num ob,gh_exists_map D real ad dc th pt index num ob⟩

#print axioms gh_exists_map
#print axioms gh_quantifier_derivation
end UltimateL.Intro.RankMarker
