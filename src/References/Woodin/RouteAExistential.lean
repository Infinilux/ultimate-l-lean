import RouteAAmbientTruth
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem map_push {M N : Structure.{0}} (e : M.Domain → N.Domain) {n}
    (ρ : Env M n) {m} (v : Fin m → M.Domain) :
    image_env_l e (rt_push_d ρ m v) = rt_push_d (image_env_l e ρ) m (fun i => e (v i)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rt_push_d,image_env_push_l,ih]

private theorem push_closed {n m} (a b : Env M n) (eq : a.bound=b.bound) (v : Fin m → M.Domain) :
    (rt_push_d a m v).bound = (rt_push_d b m v).bound := by
  induction m with
  | zero => exact eq
  | succ m ih => exact funext (Fin.cases rfl (congrFun (ih (fun i => v i.succ))))

/-- Unpack a finite existential block in a real transitive cell under
bounded verification. This is NOT collection for bounded universals
of unbounded witness statements. -/
theorem bounded_block_read {n m C} (tc : M.TransitiveSet C) (nc : Nonempty {x // M.mem x C})
    (ψ : Formula 1 (n+m)) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
    (ρ : Env (rt_model_l C nc) n) (a : Env M n) (eq : ∀ i, (ρ.bound i).val=a.bound i) :
    Formula.satisfies ρ (rt_exists_m m ψ) ↔
    ∃ v : Fin m → M.Domain, (∀ i,M.mem (v i) C) ∧ Formula.satisfies (rt_push_d a m v) ψ := by
  have read (v : Fin m → (rt_model_l C nc).Domain) :
      Formula.satisfies (rt_push_d ρ m v) ψ ↔ Formula.satisfies (rt_push_d a m (fun i => (v i).val)) ψ := by
    refine (rt_model_delta_l tc nc dl _).trans ?_
    rw [map_push (M := rt_model_l C nc) (N := M) (fun z : (rt_model_l C nc).Domain => (z.val : M.Domain)) ρ v]
    exact Formula.closed_env_l ψ cl (push_closed _ _ (funext eq) _)
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨fun i => (v i).val,fun i => (v i).property,(read v).mp h⟩
  · rintro ⟨v,vc,h⟩
    let v' (i : Fin m) : (rt_model_l C nc).Domain := ⟨v i,vc i⟩
    exact ⟨v',(read v').mpr h⟩

/-- Actual local witness reflection into T. The C used for the transfer
is chosen AFTER seeing all source witnesses; they need not be in H. -/
theorem finite_positive_under_collapse {U H T P Cs w Ops R h0 : M.Domain}
    (sys : System Z U H T P Cs w Ops R h0) {n m}
    (ψ : Formula 1 (n+m)) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
    (served : Served Cs w Ops R (rt_exists_m m ψ) ((rt_exists_closed_l ψ).mpr cl))
    (a b : Env M n) (map : ∀ i, Rd_entry_d (a.bound i) (b.bound i) P)
    (v : Fin m → M.Domain) (vu : ∀ j,M.mem (v j) U) (yes : Formula.satisfies (rt_push_d a m v) ψ) :
    ∃ v' : Fin m → M.Domain, (∀ i,M.mem (v' i) T) ∧ Formula.satisfies (rt_push_d b m v') ψ := by
  obtain ⟨i,C,ic,all⟩ := sys.cover (h0 :: (List.ofFn a.bound ++ List.ofFn v)) (fun y hy => by
    rcases List.mem_cons.mp hy with eq|h
    · exact eq ▸ sys.sub h0 sys.ht
    rcases List.mem_append.mp h with h|h
    · obtain ⟨j,eq⟩ := List.mem_ofFn.mp h; exact eq ▸ sys.sub _ (sys.iso.function.bound_l (map j)).1
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp h; exact eq ▸ vu j)
  have ac j := all _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))
  have vc j := all _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))
  obtain ⟨D,dt,pc⟩ := sys.iso.function.2.1 C (sys.names i C ic)
  have tc := (sys.cells i C ic).1
  have rc := (sys.cells i C ic).2
  have td := (restrict_collapse_cell Z sys.tt sys.iso tc pc).1
  obtain ⟨nc,nd,e,η,vals,cmp⟩ := paired_cell_formula Z sys.tt sys.iso tc rc pc sys.pairH sys.apps
    h0 (all _ (.head _)) sys.ht (rt_exists_m m ψ) ((rt_exists_closed_l ψ).mpr cl)
    (served i C ic) a.bound b.bound ac map
  have left := (bounded_block_read tc nc ψ cl dl e a (fun j => (vals j).1)).mpr ⟨v,vc,yes⟩
  obtain ⟨v',vd,truth⟩ := (bounded_block_read td nd ψ cl dl η b (fun j => (vals j).2)).mp (cmp.mp left)
  exact ⟨v',fun j => sys.tt D dt _ (vd j),truth⟩

#print axioms bounded_block_read
#print axioms finite_positive_under_collapse
end UltimateL.RouteA
