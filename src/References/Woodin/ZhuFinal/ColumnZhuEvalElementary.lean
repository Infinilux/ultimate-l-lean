import ColumnZhuEvalFinite

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 4000000

/-- All standard finite, nonempty-parameter witness queries over actual H.
This asks for no nonstandard internal satisfaction agreement. -/
noncomputable def ZhuFiniteWitness (E H : M.Domain) (hn : Nonempty {x // M.mem x H}) : Prop :=
  ∀ (n : Nat) (φ : UnarySchema (n+1)) (ρ : Env (rt_model_l H hn) (n+1)),
    (∀ i,M.mem (ρ.bound i).val E) → (∃ y,φ.denote ρ y) →
    ∃ y : (rt_model_l H hn).Domain,M.mem y.val E∧φ.denote ρ y

theorem zhu_finite_witness_ext
    (ext : Extensional M) {E H : M.Domain} (tr : M.TransitiveSet H)
    (sub : M.MemberSubset E H) (hn : Nonempty {x // M.mem x H})
    (wit : ZhuFiniteWitness E H hn) : Mc_ext_d E := by
  intro a ae b be same
  let N := rt_model_l H hn
  let aN : N.Domain := ⟨a,sub _ ae⟩
  let bN : N.Domain := ⟨b,sub _ be⟩
  apply ext.eq_of_same_members
  intro x
  constructor
  · intro xa
    apply Classical.byContradiction
    intro xb
    let φ : UnarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 1)) (.neg (.mem .newest (.bound 2)))}
    let ρ : Env N 2 := ⟨fun i=>[aN,bN].get i,fun _=>aN⟩
    have rd y : φ.denote ρ y ↔ M.mem y.val a ∧ ¬M.mem y.val b := by
      simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
      rfl
    obtain ⟨y,yE,hy⟩ := wit 1 φ ρ (Fin.cases ae (Fin.cases be (fun i=>Fin.elim0 i)))
      ⟨⟨x,tr a (sub _ ae) x xa⟩,(rd _).mpr ⟨xa,xb⟩⟩
    exact ((rd y).mp hy).2 ((same y.val yE).mp ((rd y).mp hy).1)
  · intro xb
    apply Classical.byContradiction
    intro xa
    let φ : UnarySchema 2 := {code := closedₛ .conj (.neg (.mem .newest (.bound 1))) (.mem .newest (.bound 2))}
    let ρ : Env N 2 := ⟨fun i=>[aN,bN].get i,fun _=>aN⟩
    have rd y : φ.denote ρ y ↔ ¬M.mem y.val a ∧ M.mem y.val b := by
      simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
      rfl
    obtain ⟨y,yE,hy⟩ := wit 1 φ ρ (Fin.cases ae (Fin.cases be (fun i=>Fin.elim0 i)))
      ⟨⟨x,tr b (sub _ be) x xb⟩,(rd _).mpr ⟨xa,xb⟩⟩
    exact ((rd y).mp hy).1 ((same y.val yE).mpr ((rd y).mp hy).2)

theorem zhu_finite_witness_subset {E H : M.Domain}
    (sub : M.MemberSubset E H) (hn : Nonempty {x // M.mem x H}) (wit : ZhuFiniteWitness E H hn)
    {a b : M.Domain} (ae : M.mem a E) (be : M.mem b E) :
    (∀ x,M.mem x E→M.mem x a→M.mem x b) ↔
    ∀ x,M.mem x H→M.mem x a→M.mem x b := by
  constructor
  · intro h x xH xa
    apply Classical.byContradiction
    intro xb
    let N := rt_model_l H hn
    let aN : N.Domain := ⟨a,sub _ ae⟩
    let bN : N.Domain := ⟨b,sub _ be⟩
    let φ : UnarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 1)) (.neg (.mem .newest (.bound 2)))}
    let ρ : Env N 2 := ⟨fun i=>[aN,bN].get i,fun _=>aN⟩
    have rd y : φ.denote ρ y ↔ M.mem y.val a ∧ ¬M.mem y.val b := by
      simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
      rfl
    obtain ⟨y,yE,hy⟩ := wit 1 φ ρ (Fin.cases ae (Fin.cases be (fun i=>Fin.elim0 i)))
      ⟨⟨x,xH⟩,(rd _).mpr ⟨xa,xb⟩⟩
    exact ((rd y).mp hy).2 (h y.val yE ((rd y).mp hy).1)
  · exact fun h x xe=>h x (sub _ xe)

theorem zhu_finite_witness_push {E H : M.Domain}
    (sub : M.MemberSubset E H) (hn : Nonempty {x // M.mem x H})
    (wit : ZhuFiniteWitness E H hn) (en : Nonempty {x // M.mem x E})
    {n : Nat} (pos : 0<n) (ρ : Env (rt_model_l E en) n) (φ : Formula 1 (n+1))
    (cl : φ.FreeClosed)
    (ex : ∃ y,Formula.satisfies ((image_env_l (N:=rt_model_l H hn) (fun (a : (rt_model_l E en).Domain)=>
      (⟨a.val,sub _ a.property⟩ : (rt_model_l H hn).Domain)) ρ).push y) φ) :
    ∃ y : (rt_model_l E en).Domain,
      Formula.satisfies ((image_env_l (N:=rt_model_l H hn) (fun (a : (rt_model_l E en).Domain)=>
        (⟨a.val,sub _ a.property⟩ : (rt_model_l H hn).Domain)) ρ).push
          ⟨y.val,sub _ y.property⟩) φ := by
  cases n with
  | zero => omega
  | succ k =>
    let ψ : UnarySchema (k+1) := {code := closedₛ[cl] φ}
    let σ := image_env_l (N:=rt_model_l H hn) (fun (a : (rt_model_l E en).Domain)=>
      (⟨a.val,sub _ a.property⟩ : (rt_model_l H hn).Domain)) ρ
    obtain ⟨y,ye,hy⟩ := wit k ψ σ (fun i=>(ρ.bound i).property)
      (by simpa only [ψ,schema_eval] using ex)
    refine ⟨⟨y.val,ye⟩,?_⟩
    change Formula.satisfies (σ.push ⟨y.val,sub _ ye⟩) φ
    have eq : (⟨y.val,sub _ ye⟩ : (rt_model_l H hn).Domain)=y := Subtype.ext rfl
    rw [eq]
    simpa only [ψ,schema_eval] using hy

/-- Exact standard finite elementarity of the evaluated set. All comparisons
of defined atomic predicates are repaired using real witness closure. -/
theorem zhu_eval_finite_elementary
    {E H : M.Domain} (sub : M.MemberSubset E H)
    (hn : Nonempty {x // M.mem x H}) (en : Nonempty {x // M.mem x E})
    (wit : ZhuFiniteWitness E H hn)
    {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed) (pos : 0<n)
    (ρ : Env (rt_model_l E en) n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (N:=rt_model_l H hn) (fun (a : (rt_model_l E en).Domain)=>
      (⟨a.val,sub _ a.property⟩ : (rt_model_l H hn).Domain)) ρ) φ := by
  let e : (rt_model_l E en).Domain→(rt_model_l H hn).Domain := fun a=>⟨a.val,sub _ a.property⟩
  change Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e ρ) φ
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at cl
  case truth => simp only [Formula.satisfies_truth_iff]
  case falsum => simp only [Formula.satisfies_falsum_iff]
  case mem x y => 
    obtain ⟨i,rfl⟩ := rt_term_l x cl.1
    obtain ⟨j,rfl⟩ := rt_term_l y cl.2
    rfl
  case atom s hs ts =>
    obtain ⟨i,hi⟩ := rt_term_l (ts.get 0) (cl 0)
    obtain ⟨j,hj⟩ := rt_term_l (ts.get 1) (cl 1)
    let a := ρ.bound i
    let b := ρ.bound j
    have h := zhu_finite_witness_subset sub hn wit a.property b.property
    have h' := zhu_finite_witness_subset sub hn wit b.property a.property
    cases s with
    | subset =>
      simp only [Formula.satisfies_atom_subset_iff,hi,hj,Term.eval_bound]
      exact ⟨fun p x=>h.mp (fun u hu=>p ⟨u,hu⟩) x.val x.property,
        fun p x=>h.mpr (fun u hu=>p ⟨u,hu⟩) x.val x.property⟩
    | extensionalEq =>
      simp only [Formula.satisfies_atom_extensionalEq_iff,hi,hj,Term.eval_bound]
      exact ⟨fun p x=>⟨h.mp (fun u hu=>(p ⟨u,hu⟩).mp) x.val x.property,
          h'.mp (fun u hu=>(p ⟨u,hu⟩).mpr) x.val x.property⟩,
        fun p x=>⟨h.mpr (fun u hu=>(p ⟨u,hu⟩).mp) x.val x.property,
          h'.mpr (fun u hu=>(p ⟨u,hu⟩).mpr) x.val x.property⟩⟩
  case neg φ ih => exact not_congr (ih cl pos ρ)
  case conj φ ψ ih jh => exact and_congr (ih cl.1 pos ρ) (jh cl.2 pos ρ)
  case disj φ ψ ih jh => exact or_congr (ih cl.1 pos ρ) (jh cl.2 pos ρ)
  case imp φ ψ ih jh => exact imp_congr (ih cl.1 pos ρ) (jh cl.2 pos ρ)
  case iff φ ψ ih jh => exact iff_congr (ih cl.1 pos ρ) (jh cl.2 pos ρ)
  case existsE φ ih =>
    simp only [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨e x,by simpa only [image_env_push_l] using (ih cl (by omega) (ρ.push x)).mp hx⟩
    · intro ex
      obtain ⟨x,hx⟩ := zhu_finite_witness_push sub hn wit en pos ρ φ cl ex
      refine ⟨x,(ih cl (by omega) (ρ.push x)).mpr ?_⟩
      rw [image_env_push_l]
      exact hx
  case forallE φ ih =>
    simp only [Formula.satisfies_forall_iff]
    constructor
    · intro h x
      apply Classical.byContradiction
      intro nh
      obtain ⟨y,hy⟩ := zhu_finite_witness_push sub hn wit en pos ρ (.neg φ) cl ⟨x,nh⟩
      have hh := (ih cl (by omega) (ρ.push y)).mp (h y)
      rw [image_env_push_l] at hh
      exact hy hh
    · intro h x
      exact (ih cl (by omega) (ρ.push x)).mpr (by simpa only [image_env_push_l] using h (e x))

#print axioms zhu_finite_witness_ext
#print axioms zhu_finite_witness_subset
#print axioms zhu_finite_witness_push
#print axioms zhu_eval_finite_elementary
end UltimateL.RouteCol
