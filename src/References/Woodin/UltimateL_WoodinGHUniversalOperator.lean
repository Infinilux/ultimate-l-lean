import UltimateL_WoodinGHTransformComposition

/-! A continuous universal real quantifier over a closed relation.
Flip the arbitrary input once to obtain supported rows and use the
negative projection on that supported table. -/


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

set_option maxHeartbeats 1500000 in
set_predicate GhForallMap / ghForallMap_m (w θ I P D J₀) in M using Z, Z.1, J :=
  ⟪∃ X p T E N, Od_d(X) ∧ GhFamily(w,P,I,D,X) ∧ GhTransform(w,θ,I,X,p,T,E) ∧
    Od_d(N) ∧ GhEnumeration(w,N) ∧ GhFiniteRead(w,N,T) ∧
    ∀ F W, rd_entry0_sat_l(F,W,T) → ∀ x, Fn0_d(w,w,x) →
      (GhAccept(w,p,W,x) ↔ ∀ y, Fn0_d(w,w,y) → GhClosedPair(w,J₀,x,y) → GhAccept(w,P,F,y))⟫

include real ad dc th pt index in
set_option maxHeartbeats 2500000 in
theorem gh_forall_map (num : GhNumbered Z θ D) (oj : Od_d J₀) :
    GhForallMap Z w θ I P D J₀ := by
  obtain ⟨X,p,T,E,ox,fam,tr,flip,loc⟩ := gh_numbered_flip Z real ad dc th pt index num
  have small := tr.1
  have ne := tr.2.2.2.1
  have oi := gh_words_od Z real.1 (od_ordinal_l Z (real.1.isOrdinal K)) index
  obtain ⟨Y,oy,fam'⟩ := gh_family Z real.1 (th.1.mem small) oi ne.1
  obtain ⟨q,U,C,N,qt,fu,ou,on',sch,fin,project⟩ :=
    gh_project_graph Z real ad dc th small index ne oj oy fam'
  obtain ⟨E',tr'⟩ := gh_transform Z real ad dc th index qt fu ou
    (gh_family_cover Z real ad th index ne fam') (fun _ _ au => (project _ _ au).1)
  obtain ⟨B,V,cv,read⟩ := gh_compose Z real ad dc th index ox
    (gh_family_cover Z real ad th index num fam) tr fam' tr'
  refine ⟨X,q,V,B,N,ox,fam,cv,on',sch,gh_compose_slots loc fin read,?_⟩
  intro F W fw x xf
  obtain ⟨A,fa,aw⟩ := (read F W).mp fw
  obtain ⟨supp,compl⟩ := flip F A fa
  refine ((project A W aw).2 supp x xf).trans ⟨?_,?_⟩
  · intro none y yf guard
    exact Classical.byContradiction fun no => none ⟨y,yf,guard,(compl y yf).mpr no⟩
  · rintro every ⟨y,yf,guard,yes⟩
    exact (compl y yf).mp yes (every y yf guard)

theorem gh_precompose_read {N U V : M.Domain}
    (first : ∀ F A G B s, Rd_entry_d F A T → Rd_entry_d G B T →
      GhAgrees (M := M) s F G → GhAgrees (M := M) s A B)
    (second : GhFiniteRead (M := M) w N U)
    (read : ∀ F W, Rd_entry_d F W V ↔ GhViaTable (M := M) T U F W) :
    GhFiniteRead (M := M) w N V := by
  intro F W G A n s μ η fw ga sf eq sm se
  obtain ⟨L,fl,lw⟩ := (read F W).mp fw
  obtain ⟨B,gb,ba⟩ := (read G A).mp ga
  exact second L W B A n s μ η lw ba sf
    (fun i hi t it => first F L G B t fl gb (eq i hi t it)) sm se

include index in
theorem gh_postcompose_read {N U V : M.Domain}
    (first : GhFiniteRead (M := M) w N T)
    (second : ∀ F A G B s, Rd_entry_d F A U → Rd_entry_d G B U →
      GhAgrees (M := M) s F G → GhAgrees (M := M) s A B)
    (read : ∀ F W, Rd_entry_d F W V ↔ GhViaTable (M := M) T U F W)
    (mid : ∀ F L, Rd_entry_d F L T → ∃ B, Fn0_d I B L)
    (last : ∀ L W, Rd_entry_d L W U → ∃ B, Fn0_d I B W) :
    GhFiniteRead (M := M) w N V := by
  intro F W G A n s μ η fw ga sf eq sm se
  obtain ⟨L,fl,lw⟩ := (read F W).mp fw
  obtain ⟨B,gb,ba⟩ := (read G A).mp ga
  obtain ⟨_,lf⟩ := mid F L fl
  obtain ⟨_,bf⟩ := mid G B gb
  obtain ⟨_,af⟩ := last B A ba
  have agree : GhAgrees (M := M) s L B := by
    intro t v ts
    have same (ti : M.mem t I) a b (ta : Rd_entry_d t a L) (tb : Rd_entry_d t b B) : a = b := by
      obtain ⟨m,_,tf⟩ := (index t).mp ti
      have fn := fn0_of_function_l K tf
      have mn : M.MemberSubset m n := by
        intro i im
        obtain ⟨j,_,d,ij,dt⟩ := fn.2.1 i im
        exact (sf.bound_l ⟨d,ij,ts d dt⟩).1
      exact first F L G B m t a b fl gb fn (fun i im => eq i (mn i im)) ta tb
    constructor
    · intro tv
      have ti := (lf.bound_l tv).1
      obtain ⟨b,_,tb⟩ := bf.2.1 t ti
      exact (same ti v b tv tb).symm ▸ tb
    · intro tv
      have ti := (bf.bound_l tv).1
      obtain ⟨a,_,ta⟩ := lf.2.1 t ti
      exact same ti a v ta tv ▸ ta
  exact (fn0_function_l K af).1.2 s μ η
    ((second L W B A s lw ba agree s μ (fun _ h => h)).mp sm) se

#print axioms gh_forall_map
#print axioms gh_precompose_read
#print axioms gh_postcompose_read
end UltimateL.Intro.RankMarker
