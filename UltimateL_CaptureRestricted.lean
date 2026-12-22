import UltimateL_CapturePack

/-!
# Localizing a definable predicate at a small rank

Only an internally represented restriction of a relation is used. It
need not be a total function. At the chosen packed input its value is
unique, which suffices for the elementary-submodel argument.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}


namespace Presented
variable {P Q : (Fin n → M.Domain) → Prop}

theorem equiv (h : Presented M r A X P) (h' : Presented M r A X Q) :
    Presented M r A X (fun v => P v ↔ Q v) := by
  apply (((h.conj h'.neg).neg).conj ((h'.conj h.neg).neg)).congr
  intro v
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun hp => Classical.byContradiction (fun nq => a ⟨hp,nq⟩),
      fun hq => Classical.byContradiction (fun np => b ⟨hq,np⟩)⟩
  · intro he
    exact ⟨fun ⟨hp,nq⟩ => nq (he.mp hp),fun ⟨hq,np⟩ => np (he.mpr hq)⟩

theorem all {P : (Fin (n+1) → M.Domain) → Prop} (h : Presented M r A X P) :
    Presented M r A X (fun v => ∀ x, M.mem x A → P (push x v)) := by
  apply h.neg.ex.neg.congr
  intro v
  exact ⟨fun t x xa => Classical.byContradiction (fun np => t ⟨x,xa,np⟩),
    fun t ⟨x,xa,np⟩ => np (t x xa)⟩

theorem member (ux : M.mem U X) (i : Fin n) :
    Presented M r A X (fun v : Fin n → M.Domain => M.mem (v i) U) := by
  apply ((ofSat (.mem i.succ 0)).specialize ux).congr
  intro v
  simp only [Sat,push_succ,push_zero]

end Presented

local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

theorem restrictedSet (Z : M.Models ZF) (ta : M.TransitiveSet A) (ba : Sub M B A)
    (ex : Elem M rd(W) A X) (ux : M.mem U X)
    (window : ∀ g, Sub M g U → M.mem g B)
    {P : (Fin 1 → M.Domain) → Prop} (pr : Presented M rd(W) A X P) :
    ∃ g, M.mem g X ∧ M.mem g B ∧ ∀ p, M.mem p g ↔ M.mem p U ∧ P (fun _ => p) := by
  obtain ⟨g,hg⟩ := pr.separate Z U
  have gb := window g (fun p h => ((hg p).mp h).1)
  have ga := ba _ gb
  have mem : Presented M rd(W) A X (fun v : Fin 2 → M.Domain => M.mem (v 0) (v 1)) :=
    Presented.ofSat (M := M) (r := rd(W)) (A := A) (X := X) (.mem 0 1 : Form 2)
  have code := (mem.equiv ((Presented.member ux 0).conj (pr.reindex (fun _ => 0)))).all
  refine ⟨g,mem_of_definable ex (code.unique_value ga ?_ ?_),gb,hg⟩
  · intro x _
    exact hg x
  · intro z za eq
    apply Z.1.eq_of_same_members
    intro p
    by_cases h : M.mem p A
    · exact (eq p h).trans (hg p).symm
    · exact ⟨fun pz => (h (ta _ za p pz)).elim,fun pg => (h (ta _ ga p pg)).elim⟩

/-- One old parameter set U must bound the *single* pair at issue.
Unlike a bound on every Skolem term graph, this is purely a rank
condition. For capture one can always use U = Vδ. -/
def Windows (M : Structure.{u}) (X R B : M.Domain) : Prop :=
  ∀ p, M.mem p R → ∃ U, M.mem U X ∧ M.mem p U ∧ ∀ g, Sub M g U → M.mem g B

theorem successor_windows (rx : M.mem R X) (pow : M.IsPowerSetOf B R) :
    Windows M X R B := fun _ h => ⟨R,rx,h,fun g sub => (pow g).mpr sub⟩

theorem limit_windows (Z : M.Models ZF) {δ : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ B)
    (cofinal : ∀ p, M.mem p B → ∃ U, M.mem U X ∧ M.mem U B ∧ M.mem p U) :
    Windows M X B B := by
  intro p hp
  obtain ⟨U,ux,ub,pu⟩ := cofinal p hp
  exact ⟨U,ux,pu,fun _ sub => rank_downward Z rank ub sub⟩

theorem localizedValue {δ : M.Domain}
    (Z : M.Models ZF) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ R)
    (lim : M.IsLimitOrdinal δ) (ta : M.TransitiveSet A) (tb : M.TransitiveSet B)
    (rb : Sub M R B) (ba : Sub M B A)
    (ex : Elem M rd(W) A X) (ey : Elem M r B Y)
    (contain : ∀ v, M.mem v X → M.mem v B → M.mem v Y)
    (win : Windows M X R B)
    {P : (Fin 1 → M.Domain) → Prop} (pr : Packed M rd(W) A X T P)
    (ty : Trace M Y R T) (zr : M.mem z R)
    (pz : P (fun _ => z)) (uniq : ∀ x, M.mem x A → P (fun _ => x) → x = z) :
    M.mem z Y := by
  obtain ⟨t,ht,Q,q,eval⟩ := pr
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total t z
  have ptr := ZF.v_kpair_mem_l Z lim rank (ty.right _ ht) zr hp
  have pb := rb _ ptr
  have tb' := rb _ (ty.right _ ht)
  have zb := rb _ zr
  obtain ⟨U,ux,pu,window⟩ := win _ ptr
  let slots : Fin 2 → Fin 3 := push 0 (fun _ => 1)
  have rel := ((q.reindex slots).conj (Presented.ofSat (.ordered 2 0 1))).ex.ex
  obtain ⟨g,gx,gb,hg⟩ := restrictedSet Z ta ba ex ux window rel
  have pg : M.mem p g := by
    apply (hg p).mpr
    refine ⟨pu,z,ba _ zb,t,ba _ tb',?_,(sat_ordered ta _ 2 0 1 (ba _ pb)).mpr hp⟩
    have eq : (fun i => push t (push z (fun _ : Fin 1 => p)) (slots i)) =
        push t (fun _ : Fin 1 => z) := by
      funext i
      exact Fin.cases rfl (fun j => by simp only [slots,push_succ]; rfl) i
    rw [eq,eval]
    exact pz
  let a := push t (fun _ : Fin 1 => g)
  have ay : ∀ i, M.mem (a i) Y := push_mem (ty.left _ ht) (fun _ => contain _ gx gb)
  let φ : Form 3 := .ex (.conj (.mem 0 3) (.ordered 0 2 1))
  have sat : Sat M r B φ (push z a) := by
    rw [show φ = .ex (.conj (.mem 0 3) (.ordered 0 2 1)) from rfl,Sat]
    exact ⟨p,pb,pg,(sat_ordered tb (push p (push z a)) 0 2 1 pb).mpr hp⟩
  obtain ⟨x,xy,s⟩ := (tarskiVaught M r B Y ey.1).mp ey φ a ay ⟨z,zb,sat⟩
  rw [show φ = .ex (.conj (.mem 0 3) (.ordered 0 2 1)) from rfl,Sat] at s
  obtain ⟨u,ub,ug,ordered⟩ := s
  have hu : KPair_d M u t x := (sat_ordered tb _ 0 2 1 ub).mp ordered
  obtain ⟨_,b,_,c,_,qc,hc⟩ := (hg u).mp ug
  have hbc : KPair_d M u c b := (sat_ordered ta _ 2 0 1 (ba _ ub)).mp hc
  obtain ⟨rfl,rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hu hbc
  have eq : (fun i => push t (push x (fun _ : Fin 1 => u)) (slots i)) =
      push t (fun _ : Fin 1 => x) := by
    funext i
    exact Fin.cases rfl (fun j => by simp only [slots,push_succ]; rfl) i
  have px := (eval (fun _ => x)).mp (eq ▸ qc)
  exact uniq x (ba _ (ey.1 _ xy)) px ▸ xy

theorem nonemptyTrace {δ : M.Domain} (Z : M.Models ZF)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ R)
    (lim : M.IsLimitOrdinal δ) (tb : M.TransitiveSet B)
    (rb : Sub M R B) (ey : Elem M r B Y) (ty : Trace M Y R T) : ∃ x, M.mem x T := by
  obtain ⟨α,ha⟩ := lim.2.1
  have ar := ZF.v_ordinal_mem_l _ Z rank ha
  obtain ⟨e,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have er := v_subset_mem_l _ rank ar (B := e) (fun x h => (empty x h).elim)
  let φ : Form 1 := .neg (.ex (.mem 0 1))
  let v : Fin 0 → M.Domain := fun i => i.elim0
  have sat : Sat M r B φ (push e v) := by
    simp only [φ,Sat,push_zero]
    exact fun ⟨x,_,h⟩ => empty _ h
  obtain ⟨x,xy,hx⟩ := (tarskiVaught M r B Y ey.1).mp ey φ v
    (fun i => i.elim0) ⟨e,rb e er,sat⟩
  simp only [φ,Sat,push_zero] at hx
  have xe : x = e := Z.1.eq_of_same_members x e (fun t =>
    ⟨fun tx => (hx ⟨t,tb _ (ey.1 _ xy) _ tx,tx⟩).elim,fun te => (empty _ te).elim⟩)
  exact ⟨e,(ty _).mpr ⟨xe ▸ xy,er⟩⟩

/-- The exact-trace argument common to 2.6.1 and 2.8.2. It assumes
only local rank windows, not the existence of any Skolem graph with
special definability or boundedness properties. -/
theorem Dcl.trace {δ H : M.Domain} (Z : M.Models ZF)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ R)
    (lim : M.IsLimitOrdinal δ) (ta : M.TransitiveSet A) (tb : M.TransitiveSet B)
    (rb : Sub M R B) (ba : Sub M B A)
    (ex : Elem M rd(W) A X) (ey : Elem M r B Y)
    (contain : ∀ v, M.mem v X → M.mem v B → M.mem v Y)
    (win : Windows M X R B)
    (ty : Trace M Y R T) (un : M.IsUnionOfTwo U X T) (d : Dcl M rd(W) A U H) :
    Trace M H R T := by
  have sa := ty.right.trans (rb.trans ba)
  have ua : Sub M U A := fun v h => ((un _).mp h).elim (ex.1 v) (sa v)
  have ne := nonemptyTrace Z rank lim tb rb ey ty
  have pair := pairClosedTrace Z rank lim tb rb ey ty
  intro z
  constructor
  · intro hz
    exact ⟨d.base ua z ((un _).mpr (Or.inr hz)),ty.right _ hz⟩
  · rintro ⟨hz,zr⟩
    obtain ⟨_,pr,_,pz,uniq⟩ := Presented.dclValue ((d z).mp hz)
    have h := Packed.ofUnion (ZF.modelsKP Z) ta sa ne pair un pr
    exact (ty z).mpr ⟨localizedValue Z rank lim ta tb rb ba ex ey contain win h ty zr pz uniq,zr⟩

end UltimateL.CaptureModel
