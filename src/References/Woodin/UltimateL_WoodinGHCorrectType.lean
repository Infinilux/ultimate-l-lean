import UltimateL_WoodinGHClubImages
import YesMetaZFC.SetTheory.Ideal.ClubNormal
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # Correct type on an ordered index set

Normal maps into a club transport the entire witness graph at once.
Only nonemptiness of the space is needed to obtain assignments into
every club. No family of choices of cofinal sequences is made in ZF. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ A R X a b B f : M.Domain}

/-- The single graph B collects witnesses to cofinality ω at every
coordinate, even when A is not countable. R is the order on A. -/
set_predicate GhCorrect / ghCorrect_m (ω κ A R a) in M :=
  ⟪Fn0_d(A,κ,a) ∧
    (∀ i x, rd_entry0_sat_l(i,x,a) →
      ∃ z ∈ x, ∀ j y, rd_entry0_sat_l(j,y,a) → rd_entry0_sat_l(j,i,R) → y ∈ z) ∧
    ∃ S B, Rq_words_d(ω,κ,S) ∧ Fn0_d(A,S,B) ∧
      ∀ i x b, rd_entry0_sat_l(i,x,a) → rd_entry0_sat_l(i,b,B) →
        (∀ n y, rd_entry0_sat_l(n,y,b) → y ∈ x) ∧
        (∀ n m y z, n ∈ m → rd_entry0_sat_l(n,y,b) → rd_entry0_sat_l(m,z,b) → y ∈ z) ∧
        ∀ t ∈ x, ∃ n y, rd_entry0_sat_l(n,y,b) ∧ t ∈ y⟫

set_predicate GhCorrectSpace / ghCorrectSpace_m (ω κ A R X) in M :=
  ⟪∀ a, a ∈ X ↔ GhCorrect(ω,κ,A,R,a)⟫

include Z in
theorem gh_correct_space (ω κ A R : M.Domain) : ∃ X, GhCorrectSpace (M := M) ω κ A R X := by
  obtain ⟨G,space⟩ := ZF.exists_functionSpace Z J A κ
  obtainₛ X,law := ⟪a ∈ G | GhCorrect(ω,κ,A,R,a)⟫
  exact ⟨X,fun a => (law a).trans ⟨And.right,fun h => ⟨(space a).mpr (fn0_function_l K h.1),h⟩⟩⟩

variable (reg : M.IsRegularCardinal J κ) (ok : GhCorrect (M := M) ω κ A R a)

set_option maxHeartbeats 800000 in
include reg ok in
theorem gh_correct_normal (cf : M.IsCofinalOrdinalSequence J f κ κ)
    (norm : M.IsContinuousOrdinalSequence J f κ) (comp : Cp0_d A κ κ a f b) :
    GhCorrect (M := M) ω κ A R b := by
  obtain ⟨af,gap,S,T,sw,tf,rows⟩ := ok
  have ff := fn0_of_function_l K cf.isSetFunctionFromTo
  have inc {x y u v} (lt : M.mem x y) (xu : Rd_entry_d x u f) (yv : Rd_entry_d y v f) :
      M.mem u v := cf.isIncreasing.2 x (ff.bound_l xu).1 y (ff.bound_l yv).1 lt u v xu yv
  refine ⟨comp.1,?_,?_⟩
  · intro i u iu
    obtain ⟨x,ix,xu⟩ := (comp.entry_l af ff).mp iu
    obtain ⟨z,zx,below⟩ := gap i x ix
    obtain ⟨v,_,zv⟩ := ff.2.1 z (reg.isCardinal.1.transitive x (ff.bound_l xu).1 z zx)
    refine ⟨v,inc zx zv xu,?_⟩
    intro j w jw ji
    obtain ⟨y,jy,yw⟩ := (comp.entry_l af ff).mp jw
    exact inc (below j y jy ji) yw zv
  obtainₛ (point) U,uf,read := ⟪i ∈ A ↦ c ∈ S | ∃ d ∈ S, rd_entry0_sat_l(i,d,T) ∧
    Cp0_d(ω,κ,κ,d,f,c)⟫ using J
  case value =>
    intro i hi
    obtain ⟨d,ds,id⟩ := tf.2.1 i hi
    have df := (sw d).mp ds
    obtain ⟨c,h⟩ := cp0_exists_l K df ff
    refine ⟨c,(sw c).mpr h.1,⟨d,ds,id,h⟩,?_⟩
    rintro c' ⟨d',_,id',h'⟩
    obtain rfl := (fn0_function_l K tf).1.2 _ _ _ id id'
    exact cp0_unique_l Z.1 df ff h h'
  refine ⟨S,U,sw,fn0_of_function_l K uf,?_⟩
  intro i u c iu ic
  obtain ⟨x,ix,xu⟩ := (comp.entry_l af ff).mp iu
  obtain ⟨_,d,ds,id,dc⟩ := (read i c).mp ic
  obtain ⟨sub,mono,cof⟩ := rows i x d ix id
  have df := (sw d).mp ds
  refine ⟨?_,?_,?_⟩
  · intro n y ny
    obtain ⟨t,nt,ty⟩ := (dc.entry_l df ff).mp ny
    exact inc (sub n t nt) ty xu
  · intro n m y z nm ny mz
    obtain ⟨s,ns,sy⟩ := (dc.entry_l df ff).mp ny
    obtain ⟨t,mt,tz⟩ := (dc.entry_l df ff).mp mz
    exact inc (mono n m s t nm ns mt) sy tz
  · intro v vu
    have lim : M.IsLimitOrdinal x := by
      obtain ⟨z,zx,_⟩ := gap i x ix
      refine ⟨reg.isCardinal.1.mem (ff.bound_l xu).1,⟨z,zx⟩,?_⟩
      intro t tx
      obtain ⟨n,y,ny,ty⟩ := cof t tx
      exact ⟨y,sub n y ny,ty⟩
    obtain ⟨E,H,res,ran,un⟩ := norm.2 x (ff.bound_l xu).1 u ⟨lim,xu⟩
    obtain ⟨y,yh,vy⟩ := (un v).mp vu
    obtain ⟨j,jy⟩ := (ran y).mp yh
    obtain ⟨jx,jy⟩ := (res.2 j y).mp jy
    obtain ⟨n,z,nz,jz⟩ := cof j jx
    obtain ⟨w,wk,zw⟩ := ff.2.1 z (df.bound_l nz).2
    exact ⟨n,w,(dc.entry_l df ff).mpr ⟨z,nz,zw⟩,(reg.isCardinal.1.mem wk).transitive y (inc jz jy zw) v vy⟩

variable (space : GhCorrectSpace (M := M) ω κ A R X) (ne : ∃ a, M.mem a X)

include reg space ne in
theorem gh_correct_rich (C : M.Domain) (club : Oc_club_d κ C) :
    ∃ a, M.mem a X ∧ GhInside a C := by
  obtain ⟨f,cf,norm,sel⟩ := ZF.cf_normal_cofinal_l J Z reg club.1.1 club.2
  obtainₛ Q,ran := ⟪ranₛ(f)⟫ via cf.isSetFunctionFromTo
  have sub := oc_normal_range_subset_l J Z cf norm ran club.1 sel
  obtain ⟨a,ha⟩ := ne
  have good := (space a).mp ha
  have ff := fn0_of_function_l K cf.isSetFunctionFromTo
  obtain ⟨b,h⟩ := cp0_exists_l K good.1 ff
  refine ⟨b,(space b).mpr (gh_correct_normal Z reg good cf norm h),?_⟩
  intro i y iy
  obtain ⟨x,_,xy⟩ := (h.entry_l good.1 ff).mp iy
  exact sub y ((ran y).mpr ⟨x,xy⟩)

include reg space ne in
theorem gh_correct_measure (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (part : GhPartition (M := M) κ X) (active : ∃ i, M.mem i A) :
    ∃ U, GhClubMeasure (M := M) κ X U ∧ Maximal_d (ℳ := M) X U ∧
      Ed_complete_d κ X U ∧ Ed_nonprincipal_d U := by
  have rich := gh_correct_rich Z reg space ne
  obtain ⟨U,h⟩ := gh_club_measure_exists Z κ X
  refine ⟨U,h,gh_club_maximal Z hw wk reg rich part h,gh_club_complete Z hw wk reg rich part h,
    gh_club_nonprincipal Z hw wk reg rich h ?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := active
  obtain ⟨y,_,iy⟩ := ((space a).mp ha).1.2.1 i hi
  exact ⟨i,y,iy⟩


/- Pull back along any order preserving map. The same operation
pulls back the uniform witnesses and preserves the club of values. -/
include Z ok in
theorem gh_correct_reindex {D S t C : M.Domain} (idx : Fn0_d D A t)
    (mono : ∀ i j x y, Rd_entry_d i x t → Rd_entry_d j y t →
      Rd_entry_d i j S → Rd_entry_d x y R) (inside : GhInside a C) :
    ∃ b, Cp0_d D A κ t a b ∧ GhCorrect (M := M) ω κ D S b ∧ GhInside b C := by
  obtain ⟨af,gap,G,F,gs,ff,rows⟩ := ok
  obtain ⟨b,h⟩ := cp0_exists_l K idx af
  obtain ⟨V,v⟩ := cp0_exists_l K idx ff
  refine ⟨b,h,⟨h.1,?_,G,V,gs,v.1,?_⟩,?_⟩
  · intro i x ix
    obtain ⟨l,il,lx⟩ := (h.entry_l idx af).mp ix
    obtain ⟨z,zx,bound⟩ := gap l x lx
    refine ⟨z,zx,?_⟩
    intro j y jy ji
    obtain ⟨k,jk,ky⟩ := (h.entry_l idx af).mp jy
    exact bound k y ky (mono j i k l jk il ji)
  · intro i x d ix id
    obtain ⟨l,il,lx⟩ := (h.entry_l idx af).mp ix
    exact rows l x d lx ((v.value_l idx ff il).mp id)
  · intro i x ix
    obtain ⟨l,_,lx⟩ := (h.entry_l idx af).mp ix
    exact inside l x lx

#print axioms gh_correct_space
#print axioms gh_correct_normal
#print axioms gh_correct_rich
#print axioms gh_correct_measure
#print axioms gh_correct_reindex
end UltimateL.Intro.RankMarker
