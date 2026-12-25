import UltimateL_WoodinIssue30FixedPsi
/-!
# Issue 30: same-position uniqueness by a concrete bit readout

The only syntax supplied here is the formula saying that z is
a label of a marked initial segment at ξ, and the formula saying
that the e-th computation at the generic yields the old real y.
A code has a real marked label and an address for every old real.
Every label and every such address must agree with the indicated
set. Thus disagreements reject an alleged position rather than
giving different answers. No preselected z or assignment y ↦ e.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable (mark : UnarySchema 3) (addr : UnarySchema 2)

def Issue30Label (S G ξ z : M.Domain) : Prop :=
  mark.denote (⟨fun i => [S,G,ξ].get i,fun _ => S⟩ : Env M 3) z

def Issue30Addr (G e y : M.Domain) : Prop :=
  addr.denote (⟨fun i => [G,e].get i,fun _ => G⟩ : Env M 2) y

noncomputable def issue30Label_m {n : Nat} (S G ξ z : Term n) : Formula 1 n :=
  pred_m mark (fun i => [S,G,ξ].get i) z
noncomputable def issue30Addr_m {n : Nat} (G e y : Term n) : Formula 1 n :=
  pred_m addr (fun i => [G,e].get i) y

@[simp] theorem issue30Label_closed {n : Nat} (S G ξ z : Term n)
    (s : S.freeSupport = []) (g : G.freeSupport = []) (h : ξ.freeSupport = [])
    (q : z.freeSupport = []) : (issue30Label_m mark S G ξ z).FreeClosed :=
  pred_m_freeClosed _ _ _ (Fin.cases s (Fin.cases g (Fin.cases h (fun i => i.elim0)))) q

@[simp] theorem issue30Addr_closed {n : Nat} (G e y : Term n)
    (g : G.freeSupport = []) (a : e.freeSupport = []) (b : y.freeSupport = []) :
    (issue30Addr_m addr G e y).FreeClosed :=
  pred_m_freeClosed _ _ _ (Fin.cases g (Fin.cases a (fun i => i.elim0))) b

theorem issue30Label_sat_l {n : Nat} (ρ : Env M n) (S G ξ z : Term n) :
    Formula.satisfies ρ (issue30Label_m mark S G ξ z) ↔
      Issue30Label mark (S.eval ρ) (G.eval ρ) (ξ.eval ρ) (z.eval ρ) := by
  apply (pred_sat_l M mark ρ _ _).trans
  unfold Issue30Label
  rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
  exact Formula.closed_env_l _ mark.code.closed (funext (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))

theorem issue30Addr_sat_l {n : Nat} (ρ : Env M n) (G e y : Term n) :
    Formula.satisfies ρ (issue30Addr_m addr G e y) ↔
      Issue30Addr addr (G.eval ρ) (e.eval ρ) (y.eval ρ) := by
  apply (pred_sat_l M addr ρ _ _).trans
  unfold Issue30Addr
  rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
  exact Formula.closed_env_l _ addr.code.closed (funext (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))

set_predicate Issue30Bit / issue30Bit_m (e z) in M using (Extensional M) :=
  ⟪∃ o, Formula.satisfies_isOrdinalOne_iff(o) ∧ entry_sat_l(e,o,z)⟫

set_predicate Issue30Position / issue30Position_m (S G R ξ B) in M using (Extensional M) :=
  ⟪(∀ y ∈ B, y ∈ R) ∧ (∃ z, issue30Label_sat_l[mark] (S,G,ξ,z)) ∧
    ∃ w, Formula.satisfies_isOmega_iff(w) ∧
      (∀ y ∈ R, ∃ e ∈ w, issue30Addr_sat_l[addr] (G,e,y)) ∧
      (∀ z, issue30Label_sat_l[mark] (S,G,ξ,z) →
        ∀ e ∈ w, ∀ y ∈ R, issue30Addr_sat_l[addr] (G,e,y) → (Issue30Bit(e,z) ↔ y ∈ B))⟫


noncomputable def issue30PositionSchema : UnarySchema 4 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Position_m mark addr (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest)
    (issue30Position_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)⟩

theorem issue30Position_read (ext : Extensional M) (S G R ξ B : M.Domain) :
    Issue30Code (issue30PositionSchema mark addr) S G R ξ B ↔
      Issue30Position mark addr S G R ξ B := by
  simp only [Issue30Code,issue30PositionSchema,schema_eval,issue30Position_sat_l mark addr ext]
  rfl

theorem issue30Position_unique (ext : Extensional M) {S G R ξ B D : M.Domain}
    (h : Issue30Position mark addr S G R ξ B) (l : Issue30Position mark addr S G R ξ D) :
    B = D := by
  obtain ⟨sub,⟨z,hz⟩,w,hw,total,correct⟩ := h
  obtain ⟨sub',_,v,hv,_,agree⟩ := l
  obtain rfl := hw.eq_l ext hv
  apply ext.eq_of_same_members
  intro y
  by_cases yr : M.mem y R
  · obtain ⟨e,he,read⟩ := total y yr
    exact (correct z hz e he y yr read).symm.trans (agree z hz e he y yr read)
  · exact ⟨fun yb => (yr (sub y yb)).elim,fun yd => (yr (sub' y yd)).elim⟩

/-- Once the marked charts are coherent and every old real has an
address, the all-label clause is exactly the usual one-label clause.
No uniqueness of the address is needed. -/
theorem issue30Position_iff_mark (ext : Extensional M) {S G R ξ B w : M.Domain}
    (hw : M.IsOmega w) (sub : M.MemberSubset B R)
    (total : ∀ y, M.mem y R → ∃ e, M.mem e w ∧ Issue30Addr addr G e y)
    (coherent : ∀ z t, Issue30Label mark S G ξ z → Issue30Label mark S G ξ t → z = t) :
    Issue30Position mark addr S G R ξ B ↔
      ∃ z, Issue30Label mark S G ξ z ∧
        ∀ e, M.mem e w → ∀ y, M.mem y R → Issue30Addr addr G e y →
          (Issue30Bit (M:=M) e z ↔ M.mem y B) := by
  constructor
  · rintro ⟨_,⟨z,hz⟩,v,hv,_,correct⟩
    obtain rfl := hw.eq_l ext hv
    exact ⟨z,hz,correct z hz⟩
  · rintro ⟨z,hz,correct⟩
    exact ⟨sub,⟨z,hz⟩,w,hw,total,fun t ht => coherent z t hz ht ▸ correct⟩

theorem issue30Position_win (ext : Extensional M) {S G R U x f g ξ B : M.Domain} :
    Issue30Win (issue30PositionSchema mark addr) S G R U x f g ξ B ↔
      M.mem B U ∧ Issue30Position mark addr S G R ξ B ∧ GhFixedGoal (M:=M) x f g B R ∧
      ∀ η, M.mem η ξ → ∀ D, M.mem D U → Issue30Position mark addr S G R η D →
        ¬ GhFixedGoal (M:=M) x f g D R := by
  constructor
  · rintro ⟨bu,code,yes,earlier,_⟩
    exact ⟨bu,(issue30Position_read mark addr ext _ _ _ _ _).mp code,yes,
      fun η lt D du pos => earlier η lt D du ((issue30Position_read mark addr ext _ _ _ _ _).mpr pos)⟩
  · rintro ⟨bu,pos,yes,earlier⟩
    exact ⟨bu,(issue30Position_read mark addr ext _ _ _ _ _).mpr pos,yes,
      fun η lt D du code => earlier η lt D du ((issue30Position_read mark addr ext _ _ _ _ _).mp code),
      fun _ _ code => issue30Position_unique mark addr ext
        ((issue30Position_read mark addr ext _ _ _ _ _).mp code) pos⟩

#print axioms issue30Position_unique
#print axioms issue30Position_iff_mark
#print axioms issue30Position_win
end UltimateL.Intro.WeakCollapse
