import RouteARootDefs
import RouteAFiniteCell
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.RouteAOriginal.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem read_cell_env {C} (tc : M.TransitiveSet C) (nc : Nonempty {x // M.mem x C}) (rc : Rd_closed_d C)
    (ρ : Env (rt_model_l C nc) 7) (p : Fin 7 → M.Domain) (eq : ∀j, (ρ.bound j).val=p j) :
    Formula.satisfies ρ (finiteCellFormula kpair_convention_l) ↔ ReadWithin Z p C := by
  have first := Formula.closed_env_l (finiteCellFormula kpair_convention_l) finiteCellFormula_closed
     (ρ := ρ) (η := (⟨ρ.bound,fun _=>ρ.bound 0⟩ : Env (rt_model_l C nc) 7)) rfl
  refine first.trans ?_
  rw [← funext eq]
  exact cell_truth_iff_read Z tc nc rc ρ.bound

def FixedMenu (Cs w Ops R : M.Domain) : Prop :=
  Served Cs w Ops R (finiteCellFormula kpair_convention_l) finiteCellFormula_closed

theorem readwithin_under_collapse {U H T P Cs w Ops R h0 : M.Domain} (sys : System Z U H T P Cs w Ops R h0)
    (ut : M.TransitiveSet U) (rud : RudMenu Cs w Ops R) (stock : FixedMenu Cs w Ops R)
    (p q : Fin 7 → M.Domain) (mp : ∀j,Rd_entry_d (p j) (q j) P) :
    ReadWithin Z p U ↔ ReadWithin Z q T := by
  have pp j := sys.sub _ (sys.iso.function.bound_l (mp j)).1
  have bridge {i C D} (ic : Rd_entry_d i C Cs) (cd : Rd_entry_d C D P) (hC : M.mem h0 C)
      (inc : ∀j,M.mem (p j) C) : ReadWithin Z p C ↔ ReadWithin Z q D := by
    have tc := (sys.cells i C ic).1
    have rc := (sys.cells i C ic).2
    obtain ⟨nc,nd,e,f,vals,cmp⟩ := paired_cell_formula Z sys.tt sys.iso tc rc cd sys.pairH sys.apps h0 hC sys.ht
      (finiteCellFormula kpair_convention_l) finiteCellFormula_closed (stock i C ic) p q inc mp
    have td := (restrict_collapse_cell Z sys.tt sys.iso tc cd).1
    exact (read_cell_env Z tc nc rc e p (fun j=>(vals j).1)).symm.trans
      (cmp.trans (read_cell_env Z td nd (image_rud Z sys rud ic cd) f q (fun j=>(vals j).2)))
  constructor
  · rintro ⟨v,vu,old⟩
    obtain ⟨i,C,D,ic,cd,hc,ins,_⟩ := twin_cover Z sys ((List.ofFn p)++(List.ofFn v)) []
      (fun x hx => by
        rcases List.mem_append.mp hx with h|h
        · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact pp j
        · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact vu j) (by simp)
    have inc j := ins _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    have vic j := ins _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    obtain ⟨v',vd,yes⟩ := (bridge ic cd hc inc).mp ⟨v,vic,old⟩
    exact ⟨v',fun j=>sys.tt D (sys.iso.function.bound_l cd).2 _ (vd j),yes⟩
  · rintro ⟨v,vt,new'⟩
    obtain ⟨i,C,D,ic,cd,hc,ins,ins'⟩ := twin_cover Z sys (List.ofFn p) (List.ofFn v)
      (fun x h=>by obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h;exact pp j)
      (fun x h=>by obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h;exact vt j)
    have inc j := ins _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    have vic j := ins' _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    obtain ⟨v',vc,yes⟩ := (bridge ic cd hc inc).mpr ⟨v,vic,new'⟩
    exact ⟨v',fun j=>ut C (sys.cs.output_mem_of_pairMember ic) _ (vc j),yes⟩

theorem fixed_local_exact (p : Fin 7 → M.Domain) (X : M.Domain) :
    GhFixedLocal Z X (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) ↔ ReadWithin Z p X := by
  constructor
  · rintro ⟨c,R,n,f,g,m,F,k,H,Y,ct,rt,nt,ft,gt,mt,Ft,kt,Ht,Yt,yes⟩
    refine ⟨fun i => [c,R,n,f,g,m,F,k,H,Y].get i,?_,yes⟩
    exact Fin.cases ct (Fin.cases rt (Fin.cases nt (Fin.cases ft (Fin.cases gt
      (Fin.cases mt (Fin.cases Ft (Fin.cases kt (Fin.cases Ht (Fin.cases Yt (fun j=>j.elim0))))))))))
  · rintro ⟨v,h,yes⟩
    exact ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,yes⟩

/-- Original local OD for the same transported parameters and a fixed
root real (x'=x is permitted). Every competitor in T is reflected,
not just old or named competing reals from one earlier stage. -/
theorem fixed_local_tape {U H T P Cs w Ops R h0 : M.Domain} (sys : System Z U H T P Cs w Ops R h0)
    (ut : M.TransitiveSet U) (rud : RudMenu Cs w Ops R) (stock : FixedMenu Cs w Ops R)
    (fnstock : Served Cs w Ops R fnQuery fnClosed)
    (p q : Fin 7 → M.Domain) (mp : ∀j,Rd_entry_d (p j) (q j) P)
    (ass : GhRelativeAssignments Z U (p 0) (p 1) (p 6))
    (pos : GhFixedLocal Z U (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6))
    (neg : ∀ y,M.mem y U → GhFixedLocal Z U (p 0) (p 1) (p 2) (p 3) (p 4) y (p 6) → y=p 5) :
    GhLocalTape Z T (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) := by
  refine ⟨q 6,assignments_under_collapse Z sys fnstock (mp 0) (mp 1) (mp 6) ass.2,?_,?_⟩
  · exact (fixed_local_exact Z q T).mpr ((readwithin_under_collapse Z sys ut rud stock p q mp).mp
        ((fixed_local_exact Z p U).mp pos))
  · intro y' yt hy'
    obtain ⟨y,py⟩ := sys.iso.onto y' yt
    let ps : Fin 7 → M.Domain := fun j => [p 0,p 1,p 2,p 3,p 4,y,p 6].get j
    let qs : Fin 7 → M.Domain := fun j => [q 0,q 1,q 2,q 3,q 4,y',q 6].get j
    have maps : ∀j,Rd_entry_d (ps j) (qs j) P := Fin.cases (mp 0) (Fin.cases (mp 1) (Fin.cases (mp 2)
      (Fin.cases (mp 3) (Fin.cases (mp 4) (Fin.cases py (Fin.cases (mp 6) (fun j=>j.elim0)))))))
    have back := (fixed_local_exact Z ps U).mpr ((readwithin_under_collapse Z sys ut rud stock ps qs maps).mpr
      ((fixed_local_exact Z qs T).mp hy'))
    have eq := neg y (sys.sub _ (sys.iso.function.bound_l py).1) back
    subst y
    exact (fn0_function_l K sys.iso.function).1.2 _ _ _ py (mp 5)

#print axioms readwithin_under_collapse
#print axioms fixed_local_exact
#print axioms fixed_local_tape
end UltimateL.RouteA
