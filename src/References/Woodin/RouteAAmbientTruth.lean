import RouteAPairedCollapse
import YesMetaZFC.SetTheory.CumulativeRelative
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
structure System (U H T P Cs w Ops R h0 : M.Domain) : Prop where
  sub : M.MemberSubset H U
  ht : M.mem h0 H
  tt : M.TransitiveSet T
  iso : Mc_iso_d H T P
  cs : M.IsSetFunctionFromTo J Cs w U
  names : ∀ i C, Rd_entry_d i C Cs → M.mem C H
  cells : ∀ i C, Rd_entry_d i C Cs → M.TransitiveSet C ∧ Rd_closed_d C
  cover : ∀ L : List M.Domain, (∀ y∈L,M.mem y U) → ∃ i C,Rd_entry_d i C Cs ∧ ∀ y∈L,M.mem y C
  pairH : ∀ p a b, M.mem a H → M.mem b H → KPair_d M p a b → M.mem p H
  apps : ∀ G, Recurrent w Ops G → ∀ x r a y, M.mem x H → M.mem r R →
    KPair_d M a x r → Rd_entry_d a y G → M.mem y H
def Served {d} (Cs w Ops R : M.Domain) (φ : Formula 1 d) (cl : φ.FreeClosed) : Prop :=
  ∀ i C, Rd_entry_d i C Cs → ∀ nc : Nonempty {x // M.mem x C}, ∀ q∈ghPureQueries φ cl,
    ∃ G, Recurrent w Ops G ∧ Responds (R := R) nc q.2 G

/-- Old/new parameters in the true ambient N; a different actual cell
can be selected for every finite tuple. Certificates for unrelated
formulas are not needed. -/
theorem ambient_delta {U H T P Cs w Ops R h0 : M.Domain} (sys : System Z U H T P Cs w Ops R h0)
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (dl : φ.IsDelta0)
    (served : Served Cs w Ops R φ cl) (a b : Env M n)
    (map : ∀ i, Rd_entry_d (a.bound i) (b.bound i) P) :
    Formula.satisfies a φ ↔ Formula.satisfies b φ := by
  obtain ⟨i,C,ic,xC⟩ := sys.cover (h0 :: List.ofFn a.bound) (fun y hy => by
    rcases List.mem_cons.mp hy with eq|h
    · exact eq ▸ sys.sub h0 sys.ht
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp h
    exact eq ▸ sys.sub _ (sys.iso.function.bound_l (map j)).1)
  have ac j := xC _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  obtain ⟨D,_,pc⟩ := sys.iso.function.2.1 C (sys.names i C ic)
  have tc := (sys.cells i C ic).1
  have rc := (sys.cells i C ic).2
  have td := (restrict_collapse_cell Z sys.tt sys.iso tc pc).1
  obtain ⟨nc,nd,ρ,η,vals,truth⟩ := paired_cell_formula Z sys.tt sys.iso tc rc pc
    sys.pairH sys.apps h0 (xC _ (.head _)) sys.ht φ cl (served i C ic) a.bound b.bound ac map
  have old := (rt_model_delta_l tc nc dl ρ).trans
    (Formula.closed_env_l φ cl (η := a) (funext (fun j => (vals j).1)))
  have new' := (rt_model_delta_l td nd dl η).trans
    (Formula.closed_env_l φ cl (η := b) (funext (fun j => (vals j).2)))
  exact old.symm.trans (truth.trans new')

noncomputable def rankQuery : Formula 1 5 :=
  vc_matrix_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
theorem rankClosed : rankQuery.FreeClosed := by apply vc_matrix_m_freeClosed <;> rfl

/-- Actual relative cumulative level in T recovered from the source's
two real rank witnesses, with every target test element quantified. -/
theorem rank_under_collapse {U H T P Cs w Ops R h0 : M.Domain} (sys : System Z U H T P Cs w Ops R h0)
    (served : Served Cs w Ops R rankQuery rankClosed) {a X B F a' X' B' F' : M.Domain}
    (aa : Rd_entry_d a a' P) (xx : Rd_entry_d X X' P) (bb : Rd_entry_d B B' P) (ff : Rd_entry_d F F' P)
    (old : ∀ t, M.mem t U → Vc_d a X B F t) : Vr_d T a' X' := by
  refine ⟨B',F',(sys.iso.function.bound_l bb).2,(sys.iso.function.bound_l ff).2,?_⟩
  intro t' ht
  obtain ⟨t,pt⟩ := sys.iso.onto t' ht
  let ρ : Env M 5 := ⟨fun i => [a,X,B,F,t].get i,fun _ => t⟩
  let η : Env M 5 := ⟨fun i => [a',X',B',F',t'].get i,fun _ => t'⟩
  have mp : ∀ i,Rd_entry_d (ρ.bound i) (η.bound i) P :=
    Fin.cases aa (Fin.cases xx (Fin.cases bb (Fin.cases ff (Fin.cases pt (fun i => i.elim0)))))
  have cmp := ambient_delta Z sys rankQuery rankClosed (vc_matrix_delta_l ..) served ρ η mp
  exact (vc_matrix_sat_l K η ..).mp (cmp.mp ((vc_matrix_sat_l K ρ ..).mpr
    (old t (sys.sub _ (sys.iso.function.bound_l pt).1))))

noncomputable def fnQuery : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
theorem fnClosed : fnQuery.FreeClosed := by apply fn0_m_freeClosed <;> rfl
/-- Every actual target h, including possible new competitors, is
classified by E' correctly in T. No external absolute function space. -/
theorem assignments_under_collapse {U H T P Cs w Ops R h0 : M.Domain}
    (sys : System Z U H T P Cs w Ops R h0) (served : Served Cs w Ops R fnQuery fnClosed)
    {X X' E E' u u' : M.Domain} (ux : Rd_entry_d u u' P) (xx : Rd_entry_d X X' P) (ee : Rd_entry_d E E' P)
    (old : ∀ h,M.mem h U → (M.mem h E ↔ M.IsSetFunctionFromTo J h u X)) :
    M.mem E' T ∧ ∀ h,M.mem h T → (M.mem h E' ↔ M.IsSetFunctionFromTo J h u' X') := by
  refine ⟨(sys.iso.function.bound_l ee).2,?_⟩
  intro h' ht
  obtain ⟨h,ph⟩ := sys.iso.onto h' ht
  let ρ : Env M 3 := ⟨fun i => [u,X,h].get i,fun _ => h⟩
  let η : Env M 3 := ⟨fun i => [u',X',h'].get i,fun _ => h'⟩
  have mp : ∀ i,Rd_entry_d (ρ.bound i) (η.bound i) P := Fin.cases ux (Fin.cases xx (Fin.cases ph (fun i => i.elim0)))
  have cmp := ambient_delta Z sys fnQuery fnClosed (fn0_delta_l ..) served ρ η mp
  have fs := (fn0_sat_l K.1 ρ ..).symm.trans (cmp.trans (fn0_sat_l K.1 η ..))
  exact (sys.iso.member _ _ _ _ ph ee).symm.trans ((old h (sys.sub _ (sys.iso.function.bound_l ph).1)).trans
    (⟨fun f => fn0_function_l K (fs.mp (fn0_of_function_l K f)),
      fun f => fn0_function_l K (fs.mpr (fn0_of_function_l K f))⟩))
#print axioms ambient_delta
#print axioms rank_under_collapse
#print axioms assignments_under_collapse
end UltimateL.RouteA
