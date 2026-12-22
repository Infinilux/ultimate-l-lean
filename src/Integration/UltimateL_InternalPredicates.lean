import UltimateL_InternalRows

/-! # Reading a binary truth relation from one lifted unary predicate -/
namespace UltimateL.Sealing.InternalRows
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable def bare : {n : Nat} → Formula 0 n → Pf_formula n
  | _, .falsum => .falsum
  | _, .truth => .truth
  | _, .mem s t => .conj (.mem s t) (.neg (pf_equal_m s t))
  | _, .atom _ h _ => by have h : (0 : Nat) < 0 := h; omega
  | _, .neg φ => .neg (bare φ)
  | _, .conj φ ψ => .conj (bare φ) (bare ψ)
  | _, .disj φ ψ => .disj (bare φ) (bare ψ)
  | _, .imp φ ψ => .imp (bare φ) (bare ψ)
  | _, .iff φ ψ => .iff (bare φ) (bare ψ)
  | _, .forallE φ => .forallE (bare φ)
  | _, .existsE φ => .existsE (bare φ)

theorem bare_closed {n} (φ : Formula 0 n) (h : φ.FreeClosed) : (bare φ).FreeClosed := by
  induction φ <;> simp only [bare,Definitional.Formula.FreeClosed] at h ⊢
  case atom _ lt _ => have hn : (0 : Nat) < 0 := lt; omega
  case mem s t =>
    refine ⟨h,?_⟩
    intro i
    exact Fin.cases h.1 (fun i => Fin.cases h.2 (fun j => Fin.elim0 j) i) i
  case neg φ ih | forallE φ ih | existsE φ ih => exact ih h
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    exact ⟨ih h.1,jh h.2⟩

variable {X U K w : M.Domain} (tr : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X}) (sub : M.MemberSubset U X)
local_alias "N" => rt_model_l X nx
local_alias "D" => pf_expand_l N (fun a => M.mem a.val U)

include Z in
theorem bare_sat {n} (φ : Formula 0 n) (ρ : Env D n) :
    Pf_sat_d ρ (bare φ) ↔ Definitional.Semantics.satisfies Semantics.interpretation
      (⟨ρ.bound,ρ.free⟩ : Env N n) φ := by
  induction φ <;> simp only [bare, Pf_sat_d, Definitional.Semantics.satisfies]
  case atom _ h _ => have h : (0 : Nat) < 0 := h; omega
  case mem s t =>
    let x := s.eval ρ
    let y := t.eval ρ
    change ((M.mem x.val y.val ∨ x = y ∧ M.mem x.val U) ∧ ¬ x = y) ↔ M.mem x.val y.val
    exact ⟨fun h => h.1.elim id (fun h' => (h.2 h'.1).elim),
      fun h => ⟨.inl h,fun e => KP.mem_irrefl_d (ZF.modelsKP Z) y.val
        (congrArg Subtype.val e ▸ h)⟩⟩
  case neg φ ih => exact not_congr (ih ρ)
  case conj φ ψ ih jh => exact and_congr (ih ρ) (jh ρ)
  case disj φ ψ ih jh => exact or_congr (ih ρ) (jh ρ)
  case imp φ ψ ih jh => exact imp_congr (ih ρ) (jh ρ)
  case iff φ ψ ih jh => exact iff_congr (ih ρ) (jh ρ)
  case forallE φ ih => exact forall_congr' fun x => ih (ρ.push x)
  case existsE φ ih => exact exists_congr fun x => ih (ρ.push x)

noncomputable def pureTest {n} (φ : Formula 1 n) := bare (source_core_l φ)

theorem pure_closed {n} (φ : Formula 1 n) (h : φ.FreeClosed) : (pureTest φ).FreeClosed :=
  bare_closed _ (source_core_closed_l φ h)

include Z in
theorem pure_sat {n} (φ : Formula 1 n) (ρ : Env D n) :
    Pf_sat_d ρ (pureTest φ) ↔ Formula.satisfies (⟨ρ.bound,ρ.free⟩ : Env N n) φ :=
  (bare_sat Z nx _ ρ).trans (source_core_sat_l φ _)

noncomputable def edge {n} (i x f : Term n) : Pf_formula n :=
  pureTest (Formula.orderedPairMem kpair_convention_l i x f)
noncomputable def valid {n} (o f : Term n) : Pf_formula n :=
  pureTest (.conj (Formula.isFunction kpair_convention_l f) (Formula.isDomain kpair_convention_l o f))
noncomputable def hit {n} (p f : Term n) : Pf_formula n :=
  .existsE (.conj (pureTest (kpair_convention_l.code .newest p.weaken f.weaken))
    (.mem .newest .newest))

include Z tr in
theorem edge_sat {n} (ρ : Env D n) (i x f : Term n) :
    Pf_sat_d ρ (edge i x f) ↔ Rd_entry_d (i.eval ρ).val (x.eval ρ).val (f.eval ρ).val :=
  (pure_sat Z nx _ ρ).trans (rt_entry_formula_l tr nx Z.1 _ _ _ _)

include tr in
theorem valid_sat (space : M.IsFunctionSpace I K w X) {n} (ρ : Env D n) (o f : Term n)
    (ow : (o.eval ρ).val = w) : Pf_sat_d ρ (valid o f) ↔ M.mem (f.eval ρ).val K := by
  let hp := KP.exists_pair (ZF.modelsKP Z)
  refine (pure_sat Z nx _ ρ).trans ((Formula.satisfies_conj_iff _ _ _).trans
    ((and_congr (rt_function_formula_l tr nx Z.1 hp _ _) (rt_domain_formula_l tr nx Z.1 hp _ _ _)).trans ?_))
  subst w
  refine Iff.trans ?_ (space _).symm
  constructor
  · rintro ⟨fn,dom⟩
    refine ⟨fn,dom,fun i hi => ?_⟩
    obtain ⟨x,hx⟩ := (dom i).mp hi
    exact ⟨x,(rd_entry_transitive_l tr (f.eval ρ).property hx).2,hx⟩
  · exact fun h => ⟨h.1,h.2.1⟩

include Z tr sub in
theorem hit_sat {n} (ρ : Env D n) (p f : Term n) :
    Pf_sat_d ρ (hit p f) ↔ Rd_entry_d (p.eval ρ).val (f.eval ρ).val U := by
  have read (a : D.Domain) : Pf_sat_d (ρ.push a)
      (pureTest (kpair_convention_l.code .newest p.weaken f.weaken)) ↔
      KPair_d M a.val (p.eval ρ).val (f.eval ρ).val := by
    refine (pure_sat Z nx _ _).trans ((rt_kpair_formula_l tr nx Z.1 _ _ _ _).trans ?_)
    change KPair_d M a.val (p.weaken.eval (ρ.push a)).val (f.weaken.eval (ρ.push a)).val ↔ _
    rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨a,h,m⟩
    exact ⟨a.val,(read a).mp h,Or.elim m (fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) a.val h).elim)
      (fun h => h.2)⟩
  · rintro ⟨a,h,m⟩
    exact ⟨⟨a,sub a m⟩,(read _).mpr h,Or.inr ⟨rfl,m⟩⟩


noncomputable def update {n} (o f i x g : Term n) : Pf_formula n :=
  .conj (valid o g) (.forallE (.forallE (.iff (edge (.bound 1) (.bound 0) g.weaken.weaken)
    (.disj (.conj (pf_equal_m (.bound 1) i.weaken.weaken) (pf_equal_m (.bound 0) x.weaken.weaken))
      (.conj (.neg (pf_equal_m (.bound 1) i.weaken.weaken))
        (edge (.bound 1) (.bound 0) f.weaken.weaken))))))

include tr in
theorem update_sat (space : M.IsFunctionSpace I K w X) {n}
    (ρ : Env D n) (o f i x g : Term n) (ow : (o.eval ρ).val = w) :
    Pf_sat_d ρ (update o f i x g) ↔ M.mem (g.eval ρ).val K ∧
      Senv_update_d I (f.eval ρ).val (i.eval ρ).val (x.eval ρ).val (g.eval ρ).val := by
  have read (a b : D.Domain) (t : Term n) : Pf_sat_d ((ρ.push a).push b)
      (edge (.bound 1) (.bound 0) t.weaken.weaken) ↔ Rd_entry_d a.val b.val (t.eval ρ).val := by
    apply (edge_sat Z tr nx _ _ _ _).trans
    rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken]
    rfl
  have eq (a b : D.Domain) (j : Fin (n+2)) (t : Term n) : Pf_sat_d ((ρ.push a).push b)
      (pf_equal_m (.bound j) t.weaken.weaken) ↔ (((ρ.push a).push b).bound j).val = (t.eval ρ).val := by
    change ((ρ.push a).push b).bound j = t.weaken.weaken.eval ((ρ.push a).push b) ↔ _
    rw [Definitional.Term.eval_weaken,Definitional.Term.eval_weaken]
    exact ⟨congrArg Subtype.val,Subtype.ext⟩
  have law a b := iff_congr (read a b g)
    (or_congr (and_congr (eq a b 1 i) (eq a b 0 x))
      (and_congr (not_congr (eq a b 1 i)) (read a b f)))
  refine (and_congr (valid_sat Z tr nx space ρ o g ow) Iff.rfl).trans ?_
  apply and_congr_right
  · intro hg
    constructor
    · intro h
      refine ⟨((space _).mp hg).1.1,fun a b => ?_⟩
      constructor
      · intro ab
        obtain ⟨ax,bx⟩ := rd_entry_transitive_l tr (g.eval ρ).property ab
        exact ((law ⟨a,ax⟩ ⟨b,bx⟩).mp (h _ _)).mp ab
      · intro H
        have ab : M.mem a X ∧ M.mem b X := H.elim
          (fun ⟨a',b'⟩ => ⟨a'.symm ▸ (i.eval ρ).property,b'.symm ▸ (x.eval ρ).property⟩)
          (fun h' => rd_entry_transitive_l tr (f.eval ρ).property h'.2)
        exact ((law ⟨a,ab.1⟩ ⟨b,ab.2⟩).mp (h _ _)).mpr H
    · exact fun h a b => (law a b).mpr (h.2 _ _)

theorem fc_edge {n} (i x f : Fin n) : (edge (.bound i) (.bound x) (.bound f)).FreeClosed :=
  pure_closed _ (Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl)

theorem fc_valid {n} (o f : Fin n) : (valid (.bound o) (.bound f)).FreeClosed :=
  pure_closed _ ⟨Formula.isFunction_freeClosed _ _ rfl,Formula.isDomain_freeClosed _ _ _ rfl rfl⟩

theorem fc_hit {n} (p f : Fin n) : (hit (.bound p) (.bound f)).FreeClosed :=
  ⟨pure_closed _ (kpair_convention_l.code_freeClosed _ _ _ rfl rfl rfl),rfl,rfl⟩

theorem fc_eq {n} (i j : Fin n) : (pf_equal_m (.bound i) (.bound j)).FreeClosed :=
  fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun m => Fin.elim0 m) l) k

theorem fc_update {n} (o f i x g : Fin n) :
    (update (.bound o) (.bound f) (.bound i) (.bound x) (.bound g)).FreeClosed :=
  ⟨fc_valid o g,fc_edge _ _ _,⟨fc_eq _ _,fc_eq _ _⟩,fc_eq _ _,fc_edge _ _ _⟩


/-- The slots are ω, the predicate tag, the current instruction, and
the two operands. Operands can be variables or previous truth rows. -/
inductive Test where
  | write | rel | equal | nor | some

noncomputable def Test.code : Test → Pf_formula 5
  | .write => .forallE (.imp (valid (.bound 1) (.bound 0)) (.forallE (.existsE
      (update (.bound 3) (.bound 2) (.bound 6) (.bound 1) (.bound 0)))))
  | .rel => .forallE (.imp (valid (.bound 1) (.bound 0)) (.forallE (.forallE
      (.imp (edge (.bound 6) (.bound 1) (.bound 2)) (.imp (edge (.bound 7) (.bound 0) (.bound 2))
        (.iff (hit (.bound 5) (.bound 2))
          (.disj (pureTest (.mem (.bound 1) (.bound 0)))
            (.conj (pf_equal_m (.bound 1) (.bound 0)) (hit (.bound 4) (.bound 1))))))))))
  | .equal => .forallE (.imp (valid (.bound 1) (.bound 0)) (.forallE (.forallE
      (.imp (edge (.bound 6) (.bound 1) (.bound 2)) (.imp (edge (.bound 7) (.bound 0) (.bound 2))
        (.iff (hit (.bound 5) (.bound 2)) (pf_equal_m (.bound 1) (.bound 0))))))))
  | .nor => .forallE (.imp (valid (.bound 1) (.bound 0))
      (.iff (hit (.bound 3) (.bound 0)) (.neg (.disj (hit (.bound 4) (.bound 0))
        (hit (.bound 5) (.bound 0))))))
  | .some => .forallE (.imp (valid (.bound 1) (.bound 0))
      (.iff (hit (.bound 3) (.bound 0)) (.existsE (.existsE
        (.conj (update (.bound 3) (.bound 2) (.bound 6) (.bound 1) (.bound 0))
          (hit (.bound 7) (.bound 0)))))))

theorem Test.closed (t : Test) : t.code.FreeClosed := by
  cases t
  · exact ⟨fc_valid _ _,fc_update _ _ _ _ _⟩
  · exact ⟨fc_valid _ _,fc_edge _ _ _,fc_edge _ _ _,fc_hit _ _,
      pure_closed _ ⟨rfl,rfl⟩,fc_eq _ _,fc_hit _ _⟩
  · exact ⟨fc_valid _ _,fc_edge _ _ _,fc_edge _ _ _,fc_hit _ _,fc_eq _ _⟩
  · exact ⟨fc_valid _ _,fc_hit _ _,fc_hit _ _,fc_hit _ _⟩
  · exact ⟨fc_valid _ _,fc_hit _ _,fc_update _ _ _ _ _,fc_hit _ _⟩

def Check (Z : M.Models ZF) (X U K z p i k : M.Domain) (t : Test) : Prop :=
  ∀ f : {a // M.mem a X}, M.mem f.val K →
  match t with
  | .write => ∀ x : {a // M.mem a X}, ∃ g : {a // M.mem a X},
      M.mem g.val K ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f.val i x.val g.val
  | .rel => ∀ x y : {a // M.mem a X}, Rd_entry_d i x.val f.val → Rd_entry_d k y.val f.val →
      (Rd_entry_d p f.val U ↔ M.mem x.val y.val ∨ x.val = y.val ∧ Rd_entry_d z x.val U)
  | .equal => ∀ x y : {a // M.mem a X}, Rd_entry_d i x.val f.val → Rd_entry_d k y.val f.val →
      (Rd_entry_d p f.val U ↔ x.val = y.val)
  | .nor => Rd_entry_d p f.val U ↔ ¬ (Rd_entry_d i f.val U ∨ Rd_entry_d k f.val U)
  | .some => Rd_entry_d p f.val U ↔ ∃ x g : {a // M.mem a X},
      (M.mem g.val K ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f.val i x.val g.val) ∧
        Rd_entry_d k g.val U

include tr sub in
theorem check_sat (space : M.IsFunctionSpace I K w X)
    (ρ : Env D 5) (ow : (ρ.bound 0).val = w) (t : Test) :
    Pf_sat_d ρ t.code ↔ Check Z X U K (ρ.bound 1).val (ρ.bound 2).val
      (ρ.bound 3).val (ρ.bound 4).val t := by
  have validF (f : D.Domain) := valid_sat Z tr nx space (ρ.push f) (.bound 1) (.bound 0) ow
  have upd (f x g : D.Domain) := update_sat Z tr nx space (((ρ.push f).push x).push g)
    (.bound 3) (.bound 2) (.bound 6) (.bound 1) (.bound 0) ow
  have eq (f x y : D.Domain) : Pf_sat_d (((ρ.push f).push x).push y)
      (pf_equal_m (.bound 1) (.bound 0)) ↔ x.val = y.val :=
    ⟨congrArg Subtype.val,Subtype.ext⟩
  have rel (f x y : D.Domain) : Pf_sat_d (((ρ.push f).push x).push y)
      (pureTest (.mem (.bound 1) (.bound 0))) ↔ M.mem x.val y.val :=
    pure_sat Z nx _ _
  have e₁ (f x y : D.Domain) := edge_sat Z tr nx (((ρ.push f).push x).push y)
    (.bound 6) (.bound 1) (.bound 2)
  have e₂ (f x y : D.Domain) := edge_sat Z tr nx (((ρ.push f).push x).push y)
    (.bound 7) (.bound 0) (.bound 2)
  have h₁ (f x y : D.Domain) := hit_sat Z tr nx sub (((ρ.push f).push x).push y)
    (.bound 5) (.bound 2)
  cases t
  · exact forall_congr' fun f => imp_congr (validF f)
      (forall_congr' fun x => exists_congr fun g => upd f x g)
  · exact forall_congr' fun f => imp_congr (validF f)
      (forall_congr' fun x => forall_congr' fun y => imp_congr (e₁ f x y)
        (imp_congr (e₂ f x y) (iff_congr (h₁ f x y) (or_congr (rel f x y)
          (and_congr (eq f x y) (hit_sat Z tr nx sub (((ρ.push f).push x).push y)
            (.bound 4) (.bound 1)))))))
  · exact forall_congr' fun f => imp_congr (validF f)
      (forall_congr' fun x => forall_congr' fun y => imp_congr (e₁ f x y)
        (imp_congr (e₂ f x y) (iff_congr (h₁ f x y) (eq f x y))))
  · exact forall_congr' fun f => imp_congr (validF f)
      (iff_congr (hit_sat Z tr nx sub (ρ.push f) (.bound 3) (.bound 0)) (not_congr
        (or_congr (hit_sat Z tr nx sub (ρ.push f) (.bound 4) (.bound 0))
          (hit_sat Z tr nx sub (ρ.push f) (.bound 5) (.bound 0)))))
  · exact forall_congr' fun f => imp_congr (validF f)
      (iff_congr (hit_sat Z tr nx sub (ρ.push f) (.bound 3) (.bound 0))
        (exists_congr fun x => exists_congr fun g => and_congr (upd f x g)
          (hit_sat Z tr nx sub (((ρ.push f).push x).push g) (.bound 7) (.bound 0))))


variable {Y V E j : M.Domain}

/-- What has to be transported consists of five fixed formulas, truth
of an individual row, and the graph of an assignment. -/
structure Transfer (Z : M.Models ZF) (w X Y U V E K j z : M.Domain) : Prop where
  assignment : ∀ f g, Rd_entry_d f g j → M.mem f E → M.mem g K
  test : ∀ t p i k p' i' k', Rd_entry_d p p' j → Rd_entry_d i i' j → Rd_entry_d k k' j →
    Check Z X U E z p i k t → Check Z Y V K z p' i' k' t
  hit : ∀ p p' f g, Rd_entry_d p p' j → Rd_entry_d f g j →
    (Rd_entry_d p f U ↔ Rd_entry_d p' g V)
  entry : ∀ i x y f g, M.mem i w → Rd_entry_d x y j → Rd_entry_d f g j →
    Rd_entry_d i x f → Rd_entry_d i y g

include tr sub in
theorem transfer {z : M.Domain} (ty : M.TransitiveSet Y) (ny : Nonempty {y // M.mem y Y})
    (sv : M.MemberSubset V Y) (eX : M.IsFunctionSpace I E w X)
    (eY : M.IsFunctionSpace I K w Y) (hj : M.IsSetInjectionFromTo I j X Y)
    (ww : Rd_entry_d w w j) (zz : Rd_entry_d z z j)
    (fix : ∀ i, M.mem i w → Rd_entry_d i i j)
    (e : N.Domain → (rt_model_l Y ny).Domain)
    (graph : ∀ a, Rd_entry_d a.val (e a).val j)
    (el : ∀ {n} (φ : Pf_formula n), φ.FreeClosed → ∀ ρ : Env D n,
      Pf_sat_d ρ φ ↔ Pf_sat_d (@image_env_l D
        (pf_expand_l (rt_model_l Y ny) (fun a => M.mem a.val V)) e n ρ) φ) :
    Transfer Z w X Y U V E K j z := by
  let D' := pf_expand_l (rt_model_l Y ny) (fun a => M.mem a.val V)
  let src {a b} (h : Rd_entry_d a b j) : D.Domain := ⟨a,hj.1.input_mem_of_pairMember h⟩
  have val {a b} (h : Rd_entry_d a b j) : (e (src h)).val = b :=
    hj.1.1.2 _ _ _ (graph (src h)) h
  constructor
  · intro f g fg
    let ρ : Env D 2 := ⟨fun l => [src ww,src fg].get l,fun _ => src ww⟩
    let η := @image_env_l D D' e 2 ρ
    have law : M.mem f E ↔ M.mem (e (src fg)).val K :=
      (valid_sat Z tr nx eX ρ (.bound 0) (.bound 1) rfl).symm.trans
        ((el _ (fc_valid 0 1) ρ).trans (valid_sat Z ty ny eY η _ _ (val ww)))
    rw [val fg] at law
    exact law.mp
  · intro t p i k p' i' k' pp ii kk
    let ρ : Env D 5 := ⟨fun l => [src ww,src zz,src pp,src ii,src kk].get l,fun _ => src ww⟩
    let η := @image_env_l D D' e 5 ρ
    have law := ((check_sat Z tr nx sub eX ρ rfl t).symm.trans
      ((el t.code t.closed ρ).trans (check_sat Z ty ny sv eY η (val ww) t))).mp
    change Check Z X U E z p i k t → Check Z Y V K (e (src zz)).val
      (e (src pp)).val (e (src ii)).val (e (src kk)).val t at law
    rw [val zz,val pp,val ii,val kk] at law
    exact law
  · intro p p' f g pp fg
    let ρ : Env D 2 := ⟨fun l => [src pp,src fg].get l,fun _ => src ww⟩
    let η := @image_env_l D D' e 2 ρ
    have law : Rd_entry_d p f U ↔ Rd_entry_d (e (src pp)).val (e (src fg)).val V :=
      (hit_sat Z tr nx sub ρ (.bound 0) (.bound 1)).symm.trans
        ((el _ (fc_hit 0 1) ρ).trans (hit_sat Z ty ny sv η _ _))
    rwa [val pp,val fg] at law
  · intro i x y f g iw xy fg
    have ii := fix i iw
    let ρ : Env D 3 := ⟨fun l => [src ii,src xy,src fg].get l,fun _ => src ww⟩
    let η := @image_env_l D D' e 3 ρ
    have law : Rd_entry_d i x f ↔ Rd_entry_d (e (src ii)).val (e (src xy)).val (e (src fg)).val :=
      (edge_sat Z tr nx ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
        ((el _ (fc_edge 0 1 2) ρ).trans (edge_sat Z ty ny η _ _ _))
    rw [val ii,val xy,val fg] at law
    exact law.mp

end UltimateL.Sealing.InternalRows
