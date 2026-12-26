import UltimateL_WoodinDerivedHCSameReals
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealRelation

/-! Recover the actual internal omega, all finite real coordinates, and
individual saved ordinals under a bounded comparison. The same real
domain determines omega from any graph in its common range. No
model of KP is required for the shared bounded source. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v z t q
variable {K : Structure.{u}} {M : Structure.{v}} {E : Structure.{z}} {D : Structure.{t}}

private def Digits (D : Structure.{t}) (r a : D.Domain) : Prop :=
  ∃ p, D.mem p r ∧ ∃ q, D.mem q p ∧ D.mem a q

private theorem digits_to_common (l : FullMap K M) (k : FullMap K D)
    {w r : K.Domain} (graph : Fn0_d (l.map w) (l.map w) (l.map r)) (x : D.Domain) :
    D.mem x (k.map w) ↔ Digits D (k.map r) x := by
  constructor
  · intro xw
    obtain ⟨a,aw,rfl⟩ := (k.full w x).mp xw
    obtain ⟨p,pr,q,qp,aq⟩ := (kc_digits_l graph).mp (l.mem.mpr aw)
    obtain ⟨b,br,rfl⟩ := (l.full r p).mp pr
    obtain ⟨c,cb,rfl⟩ := (l.full b q).mp qp
    exact ⟨k.map b,k.mem.mpr br,k.map c,k.mem.mpr cb,k.mem.mpr (l.mem.mp aq)⟩
  · rintro ⟨p,pr,q,qp,aq⟩
    obtain ⟨b,br,rfl⟩ := (k.full r p).mp pr
    obtain ⟨c,cb,rfl⟩ := (k.full b q).mp qp
    obtain ⟨a,ac,rfl⟩ := (k.full c x).mp aq
    exact k.mem.mpr (l.mem.mp ((kc_digits_l graph).mpr
      ⟨l.map b,l.mem.mpr br,l.map c,l.mem.mpr cb,l.mem.mpr ac⟩))

/-- Agreement on the two copies of the actual set of reals makes their
internal natural numbers agree. This uses the domain coded by a shared
graph, so the bounded cut itself need not recognize omega or totality. -/
theorem bounded_omega_eq_of_same_baire_reals
    (ZM : M.Models ZF) (ZE : E.Models ZF) (ext : Extensional D)
    (l : FullMap K M) (k : FullMap K D) (e : FullMap E D)
    {w R : K.Domain} {w' R' : E.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZM)) (l.map w) (l.map R))
    (real' : Baire_d (kp_pair_l (ZF.modelsKP ZE)) w' R')
    (reals : k.map R = e.map R') :
    k.map w = e.map w' := by
  obtain ⟨d,hd⟩ := ZF.exists_identityBijection ZM (kp_pair_l (ZF.modelsKP ZM)) (l.map w)
  obtain ⟨a,ar,rfl⟩ := (l.full R d).mp ((real.2 d).mpr hd.1.1)
  have az : D.mem (k.map a) (e.map R') := reals ▸ k.mem.mpr ar
  obtain ⟨b,br,eb⟩ := (e.full R' _).mp az
  have lo := digits_to_common l k (fn0_of_function_l (ZF.modelsKP ZM) hd.1.1)
  have hi := digits_to_common (FullMap.identity E) e
    (fn0_of_function_l (ZF.modelsKP ZE) ((real'.2 b).mp br))
  exact ext.eq_of_same_members _ _ (fun x => (lo x).trans (by rw [← eb]; exact (hi x).symm))

/-- Finite points of the actual shared real set have simultaneous exact
representatives, not a new comparison chosen for each point. -/
theorem bounded_real_parameters_of_same_baire_reals
    (l : FullMap K M) (k : FullMap K D) (e : FullMap E D)
    {R : K.Domain} {R' : E.Domain} (reals : k.map R = e.map R')
    {n : Nat} (x : Fin n → E.Domain) (real : ∀ i, E.mem (x i) R') :
    ∃ y : Fin n → K.Domain, (∀ i, M.mem (l.map (y i)) (l.map R)) ∧
      k.map ∘ y = e.map ∘ x := by
  have hit i := (k.full R _).mp (reals.symm ▸ e.mem.mpr (real i))
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice hit
  exact ⟨y,fun i => l.mem.mpr (hy i).1,funext (fun i => (hy i).2)⟩

/-- Read the exact chosen upper ordinal from below the aligned bound,
and not just a larger cofinal ordinal. -/
theorem bounded_ordinal_parameter_of_common_ceiling
    (l : FullMap K M) (k : FullMap K D) (e : FullMap E D)
    {a : K.Domain} {b β : E.Domain} (ord : M.IsOrdinal (l.map a))
    (ceiling : k.map a = e.map b) (low : E.mem β b) :
    ∃ α : K.Domain, M.IsOrdinal (l.map α) ∧ k.map α = e.map β := by
  obtain ⟨α,ha,eq⟩ := (k.full a _).mp (ceiling.symm ▸ e.mem.mpr low)
  exact ⟨α,ord.mem (l.mem.mpr ha),eq⟩

/-- If all real values line up using one fixed cofinal stage table,
the actual real set itself lines up. The ambient may have additional
reals. Each side supplies its own coverage and correctness by the
same actual stage values (ordinary collapse or countable tower). -/
theorem bounded_baire_eq_of_common_real_rows
    (ext : Extensional D) (k : FullMap K D) (e : FullMap E D)
    {R : K.Domain} {R' : E.Domain} {ι : Type q} (stage : ι → D.Domain → Prop)
    (left : ∀ x, K.mem x R → ∃ i, stage i (k.map x))
    (right : ∀ x, E.mem x R' → ∃ i, stage i (e.map x))
    (leftLive : ∀ i d, stage i d → ∃ x, K.mem x R ∧ k.map x = d)
    (rightLive : ∀ i d, stage i d → ∃ x, E.mem x R' ∧ e.map x = d) :
    k.map R = e.map R' := by
  apply ext.eq_of_same_members
  intro d
  rw [k.full,e.full]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := left x hx
    exact rightLive i _ hi
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := right x hx
    exact leftLive i _ hi

#print axioms bounded_omega_eq_of_same_baire_reals
#print axioms bounded_real_parameters_of_same_baire_reals
#print axioms bounded_ordinal_parameter_of_common_ceiling
#print axioms bounded_baire_eq_of_common_real_rows
end UltimateL.Intro.WeakCollapse
