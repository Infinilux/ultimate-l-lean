import UltimateL_WoodinGHDelayFixed
import YesMetaZFC.SetTheory.FunctionSpaceConstruction

/-! From a native sequence of one-step-delay self-maps, build the
actual chart operator and solve all response equations within ZF. -/
namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing.Reduction
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhResponseRhs / ghResponseRhs_m (w R Y E H i y) in M using Z.1 :=
  ⟪∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) ∧ ∃ f ∈ Y, rd_entry0_sat_l(i,f,E) ∧
    ∃ x ∈ R, rd_entry0_sat_l(j,x,H) ∧ rd_entry0_sat_l(x,y,f)⟫

set_predicate GhResponseOperation / ghResponseOperation_m (w R Y E H J) in M using Z.1 :=
  ⟪∀ i ∈ w, ∀ y ∈ R, rd_entry0_sat_l(i,y,J) ↔ GhResponseRhs(w,R,Y,E,H,i,y)⟫

/-- An actual sequence of selected delay maps suffices for actual
simultaneous solutions. No countable choice of sets of reals, AD, or
external standardness of omega occurs in the construction. -/
theorem gh_solve_response_equations {w R Y E : M.Domain} (real : Baire_d I w R)
    (selected : M.IsSetFunctionFromTo I E w Y)
    (fn : ∀ i f, Rd_entry_d (M := M) i f E → M.IsSetFunctionFromTo I f R R)
    (delay : ∀ i f p q x x' y y', Rd_entry_d (M := M) i f E → M.mem p w → M.SuccessorOf q p →
      Rd_entry_d (M := M) x y f → Rd_entry_d (M := M) x' y' f →
      Initial (M := M) p x x' → Initial (M := M) q y y') :
    ∃ L, M.IsSetFunctionFromTo I L w R ∧
      ∀ i j f x y, M.SuccessorOf j i → Rd_entry_d (M := M) i f E →
        Rd_entry_d (M := M) j x L → Rd_entry_d (M := M) x y f → Rd_entry_d (M := M) i y L := by
  obtain ⟨X,space⟩ := ZF.exists_functionSpace Z I w R
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨r,rf,_⟩ := ZF.exists_constantFunction Z I (source := w) zw
  have rR := (real.2 r).mpr rf
  obtain ⟨A,af,_⟩ := ZF.exists_constantFunction Z I (source := w) rR
  have unique {H i y y' : M.Domain} (hX : M.mem H X)
      (lhs : GhResponseRhs (M := M) w R Y E H i y) (rhs : GhResponseRhs (M := M) w R Y E H i y') : y = y' := by
    obtain ⟨j,_,ji,b,_,ib,x,_,jx,xy⟩ := lhs
    obtain ⟨j',_,ji',b',_,ib',x',_,jx',xy'⟩ := rhs
    obtain rfl := ji.eq Z.1 ji'
    obtain rfl := selected.1.2 _ _ _ ib ib'
    obtain rfl := ((space H).mp hX).1.2 _ _ _ jx jx'
    exact (fn i b ib).1.2 _ _ _ xy xy'
  obtainₛ F,op,read := ⟪H ∈ X ↦ J ∈ X | J ∈ X ∧ GhResponseOperation(w,R,Y,E,H,J)⟫ using I
  case total =>
    intro H hX
    obtainₛ J,jf,rows := ⟪i ∈ w ↦ y ∈ R | y ∈ R ∧ GhResponseRhs(w,R,Y,E,H,i,y)⟫ using I
    case total =>
      intro i iw
      obtain ⟨j,ji,jw⟩ := real.1.1.2 i iw
      obtain ⟨b,bY,ib⟩ := selected.2.2 i iw
      obtain ⟨x,xR,jx⟩ := ((space H).mp hX).2.2 j jw
      obtain ⟨y,yR,xy⟩ := (fn i b ib).2.2 x xR
      exact ⟨y,yR,j,jw,ji,b,bY,ib,x,xR,jx,xy⟩
    case unique =>
      exact fun _ _ _ _ one two => unique hX one.2 two.2
    exact ⟨J,(space J).mpr jf,fun i iw y yR =>
      (rows i y).trans ((and_iff_right iw).trans (and_iff_right yR))⟩
  case unique =>
    rintro H _ J J' ⟨jX,h⟩ ⟨j'X,h'⟩
    have jf := (space J).mp jX
    have j'f := (space J').mp j'X
    apply jf.1.1.eq_of_pairMember_iff Z.1 j'f.1.1
    intro i y
    exact ⟨fun iy => (h' i (jf.input_mem_of_pairMember iy) y (jf.output_mem_of_pairMember iy)).mpr
        ((h i (jf.input_mem_of_pairMember iy) y (jf.output_mem_of_pairMember iy)).mp iy),
      fun iy => (h i (j'f.input_mem_of_pairMember iy) y (j'f.output_mem_of_pairMember iy)).mpr
        ((h' i (j'f.input_mem_of_pairMember iy) y (j'f.output_mem_of_pairMember iy)).mp iy)⟩
  have contract p q H H' J J' (pw : M.mem p w) (qp : M.SuccessorOf q p)
      (HJ : Rd_entry_d (M := M) H J F) (HJ' : Rd_entry_d (M := M) H' J' F)
      (near : GhChartAgree (M := M) w R p H H') :
      GhChartAgree (M := M) w R q J J' := by
    intro i iw y yR y' y'R iy iy'
    obtain ⟨_,_,h⟩ := (read H J).mp HJ
    obtain ⟨_,_,h'⟩ := (read H' J').mp HJ'
    obtain ⟨j,jw,ji,f,_,if',x,xR,jx,xy⟩ := (h i iw y yR).mp iy
    obtain ⟨j',_,ji',f',_,if'',x',x'R,jx',xy'⟩ := (h' i iw y' y'R).mp iy'
    obtain rfl := ji.eq Z.1 ji'
    obtain rfl := selected.1.2 _ _ _ if' if''
    exact delay i f p q x x' y y' if' pw qp xy xy' (near j jw x xR x' x'R jx jx')
  obtain ⟨L,lX,fixed⟩ := gh_strict_delay_fixed_chart Z real space ((space A).mpr af) op contract
  have lf := (space L).mp lX
  refine ⟨L,lf,fun i j f x y ji if' jx xy => ?_⟩
  have iw := selected.input_mem_of_pairMember if'
  have yR := (fn i f if').output_mem_of_pairMember xy
  exact (((read L L).mp fixed).2.2 i iw y yR).mpr
    ⟨j,lf.input_mem_of_pairMember jx,ji,f,selected.output_mem_of_pairMember if',
      if',x,lf.output_mem_of_pairMember jx,jx,xy⟩

#print axioms gh_solve_response_equations
end UltimateL.Intro.Category
