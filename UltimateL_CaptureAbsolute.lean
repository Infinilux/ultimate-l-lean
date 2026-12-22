import UltimateL_CaptureImage

/-!
# Bringing the old stationary family into the target (Claim 2.8.1)

`back` is a transitive inclusion (not j). An old relation on B × B
is available in the target when the latter is closed under subsets of
that rectangle. We use this only for finite sequences and countability
witnesses. In particular, a *target* closure function can be read in
the source and its stationary witness brought back into the target.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    {k : Kind} {back : N.Domain → M.Domain}

namespace TransitiveCopy
variable (inc : TransitiveCopy N M back)
    {ω κ B E a X Y p x y g S t R V P δ : N.Domain}

include inc
theorem sub : Sub M (back X) (back Y) ↔ Sub N X Y := by
  constructor
  · exact fun h z hz => (inc.mem _ _).mp (h _ ((inc.mem _ _).mpr hz))
  · intro h z hz
    obtain ⟨v, vx, rfl⟩ := inc.at_mem hz
    exact (inc.mem _ _).mpr (h _ vx)

theorem pair : Pair_d M (back p) (back x) (back y) ↔ Pair_d N p x y := by
  constructor
  · intro h z
    exact (inc.mem z p).symm.trans ((h (back z)).trans
      (or_congr inc.inj.eq_iff inc.inj.eq_iff))
  · intro h z
    constructor
    · intro hz
      obtain ⟨v, vp, rfl⟩ := inc.at_mem hz
      exact ((h v).mp vp).imp (congrArg back) (congrArg back)
    · rintro (rfl|rfl)
      · exact (inc.mem _ _).mpr ((h x).mpr (Or.inl rfl))
      · exact (inc.mem _ _).mpr ((h y).mpr (Or.inr rfl))

theorem single : M.IsSingletonOf (back p) (back x) ↔ N.IsSingletonOf p x := by
  constructor
  · intro h z
    exact (inc.mem z p).symm.trans ((h _).trans inc.inj.eq_iff)
  · intro h z
    constructor
    · intro hz
      obtain ⟨v, vp, rfl⟩ := inc.at_mem hz
      exact congrArg back ((h v).mp vp)
    · rintro rfl
      exact (inc.mem _ _).mpr ((h x).mpr rfl)

theorem kpair : KPair_d M (back p) (back x) (back y) ↔ KPair_d N p x y := by
  constructor
  · rintro ⟨u, v, hu, hv, eq⟩
    obtain ⟨s, rfl⟩ := inc.down p u ((eq _).mpr (Or.inl rfl))
    obtain ⟨t, rfl⟩ := inc.down p v ((eq _).mpr (Or.inr rfl))
    exact ⟨s, t, inc.single.mp hu, inc.pair.mp hv, inc.pair.mp eq⟩
  · rintro ⟨u, v, hu, hv, eq⟩
    exact ⟨back u, back v, inc.single.mpr hu, inc.pair.mpr hv, inc.pair.mpr eq⟩

variable (K : M.Models KP) (L : N.Models KP)
local notation "I₀" => kp_pair_l K
local notation "J₀" => kp_pair_l L

theorem edge : M.PairMember I₀ (back x) (back y) (back g) ↔ N.PairMember J₀ x y g := by
  constructor
  · rintro ⟨q, e, h⟩
    obtain ⟨p, hp, rfl⟩ := inc.at_mem h
    exact ⟨p, inc.kpair.mp e, hp⟩
  · rintro ⟨p, e, hp⟩
    exact ⟨back p, inc.kpair.mpr e, (inc.mem p g).mpr hp⟩

theorem components {z w : M.Domain} (e : KPair_d M (back p) z w) :
    ∃ x y, back x = z ∧ back y = w := by
  obtain ⟨u, v, _, hv, hp⟩ := e
  obtain ⟨t, rfl⟩ := inc.down p v ((hp _).mpr (Or.inr rfl))
  obtain ⟨x, hx⟩ := inc.down t z ((hv _).mpr (Or.inl rfl))
  obtain ⟨y, hy⟩ := inc.down t w ((hv _).mpr (Or.inr rfl))
  exact ⟨x, y, hx, hy⟩

theorem inputs {z w : M.Domain} (e : M.PairMember I₀ z w (back g)) :
    ∃ x y, back x = z ∧ back y = w := by
  obtain ⟨p, ep, hp⟩ := e
  obtain ⟨t, rfl⟩ := inc.down g p hp
  exact inc.components ep

theorem function_iff :
    M.IsSetFunctionFromTo I₀ (back g) (back X) (back Y) ↔
      N.IsSetFunctionFromTo J₀ g X Y := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨z, w, e⟩ := h.1.1 (back p) ((inc.mem _ _).mpr hp)
      obtain ⟨x,y,rfl,rfl⟩ := inc.components e
      exact ⟨x,y,inc.kpair.mp e⟩
    · intro x y z xy xz
      exact inc.inj (h.1.2 _ _ _ ((inc.edge K L).mpr xy) ((inc.edge K L).mpr xz))
    · intro x
      constructor
      · intro hx
        obtain ⟨z,hz,e⟩ := h.2.2 (back x) ((inc.mem _ _).mpr hx)
        obtain ⟨y,rfl⟩ := inc.down Y z hz
        exact ⟨y,(inc.edge K L).mp e⟩
      · rintro ⟨y,e⟩
        exact (inc.mem _ _).mp (h.input_mem_of_pairMember ((inc.edge K L).mpr e))
    · intro x hx
      obtain ⟨z,hz,e⟩ := h.2.2 (back x) ((inc.mem _ _).mpr hx)
      obtain ⟨y,hy,rfl⟩ := inc.at_mem hz
      exact ⟨y,hy,(inc.edge K L).mp e⟩
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨t,tg,rfl⟩ := inc.at_mem hp
      obtain ⟨x,y,e⟩ := h.1.1 t tg
      exact ⟨back x,back y,inc.kpair.mpr e⟩
    · intro u v w uv uw
      obtain ⟨x,y,rfl,rfl⟩ := inc.inputs K uv
      obtain ⟨x',z,_,rfl⟩ := inc.inputs K uw
      exact congrArg back (h.1.2 _ _ _ ((inc.edge K L).mp uv) ((inc.edge K L).mp uw))
    · intro u
      constructor
      · intro hu
        obtain ⟨x,hx,rfl⟩ := inc.at_mem hu
        obtain ⟨y,_,e⟩ := h.2.2 _ hx
        exact ⟨back y,(inc.edge K L).mpr e⟩
      · rintro ⟨w,e⟩
        obtain ⟨x,y,rfl,rfl⟩ := inc.inputs K e
        exact (inc.mem _ _).mpr (h.input_mem_of_pairMember ((inc.edge K L).mp e))
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := inc.at_mem hu
      obtain ⟨y,hy,e⟩ := h.2.2 _ hx
      exact ⟨back y,(inc.mem _ _).mpr hy,(inc.edge K L).mpr e⟩

omit inc in
/-- Weak fragment of closure under B-indexed sequences. -/
def HasRelations (M : Structure.{u}) (N : Structure.{v}) (back : N.Domain → M.Domain)
    (B : N.Domain) : Prop :=
  ∀ g, (∀ p, M.mem p g → ∃ x y, M.mem x (back B) ∧ M.mem y (back B) ∧ KPair_d M p x y) →
    ∃ h, back h = g

theorem lift_graph (cl : HasRelations M N back B)
    (xb : Sub N X B) (yb : Sub N Y B)
    {g' : M.Domain} (fn : M.IsSetFunctionFromTo I₀ g' (back X) (back Y)) :
    ∃ g, back g = g' := by
  apply cl
  intro p hp
  obtain ⟨x,y,e⟩ := fn.1.1 p hp
  have h : M.PairMember I₀ x y g' := ⟨p,e,hp⟩
  exact ⟨x,y,inc.sub.mpr xb _ (fn.input_mem_of_pairMember h),
    inc.sub.mpr yb _ (fn.output_mem_of_pairMember h),e⟩

theorem countable (cl : HasRelations M N back B)
    (wb : Sub N ω B) (tb : Sub N t B)
    (size : M.CardinalLessOrEqual I₀ (back t) (back ω)) :
    N.CardinalLessOrEqual J₀ t ω := by
  obtain ⟨g,fn,inj⟩ := size
  obtain ⟨h,rfl⟩ := inc.lift_graph K cl tb wb fn
  refine ⟨h,(inc.function_iff K L).mp fn,?_⟩
  intro x y z ex ey
  exact inc.inj (inj _ _ _ ((inc.edge K L).mpr ex) ((inc.edge K L).mpr ey))

theorem sequence_space (cl : HasRelations M N back B)
    (wb : Sub N ω B) (wo : N.IsOrdinal ω)
    (seq : Fseq_space_d J₀ ω B S) :
    Fseq_space_d I₀ (back ω) (back B) (back S) := by
  intro s
  constructor
  · intro hs
    obtain ⟨u,hu,rfl⟩ := inc.at_mem hs
    obtain ⟨n,hn,f⟩ := (seq u).mp hu
    exact ⟨back n,(inc.mem _ _).mpr hn,(inc.function_iff K L).mpr f⟩
  · rintro ⟨n,hn,fn⟩
    obtain ⟨m,hm,rfl⟩ := inc.at_mem hn
    obtain ⟨u,rfl⟩ := inc.lift_graph K cl
      (fun i hi => wb i (wo.transitive m hm i hi)) (Sub.refl _ _) fn
    exact (inc.mem _ _).mpr ((seq u).mpr ⟨m,hm,(inc.function_iff K L).mp fn⟩)

/-- Downward absoluteness of stationarity, not requiring the closure
function in the source to be an image under the elementary embedding. -/
theorem stationary (Z : M.Models ZF) (ZN : N.Models ZF) (hw : N.IsOmega ω)
    (cl : HasRelations M N back B) (wb : Sub N ω B)
    {S' : M.Domain} (stat : Fs_stationary_d I₀ (back ω) (back B) S' (back a)) :
    ∃ S, Fs_stationary_d J₀ ω B S a := by
  obtain ⟨S,seq⟩ := ZF.fseq_space_exists_l J₀ ZN hw B
  have seq' := inc.sequence_space K L cl wb (ZF.omega_cardinal_l J₀ ZN hw).1 seq
  have eq : S' = back S := Z.1.eq_of_spec_l stat.1 seq'
  subst S'
  obtain ⟨t,ht⟩ := stat.2.2.1
  obtain ⟨u,hu,_⟩ := inc.at_mem ht
  refine ⟨S,seq,fun x hx => inc.sub.mp (stat.2.1 _ ((inc.mem x a).mpr hx)),⟨u,hu⟩,?_⟩
  intro F ff
  obtain ⟨x,hx,closed⟩ := stat.2.2.2 (back F) ((inc.function_iff K L).mpr ff)
  obtain ⟨m,hm,rfl⟩ := inc.at_mem hx
  refine ⟨m,hm,?_⟩
  intro n s y hn fs e
  exact (inc.mem _ _).mp (closed (back n) (back s) (back y)
    ((inc.mem n ω).mpr hn) ((inc.function_iff K L).mpr fs) ((inc.edge K L).mpr e))

/-- The old family becomes a condition in the raised tower. At the
countable tower we also pull back countability witnesses. -/
theorem old_condition (Z : M.Models ZF) (ZN : N.Models ZF) (hw : N.IsOmega ω)
    (cl : HasRelations M N back B) (wb : Sub N ω B)
    (rank : V_d J₀ δ V) (lim : N.IsLimitOrdinal δ) (bv : N.mem B V)
    (carrier : Carrier J₀ k ω V P)
    {S' : M.Domain} (stat : Fs_stationary_d I₀ (back ω) (back B) S' (back a))
    (size : ∀ m, M.mem m (back a) → Small I₀ k (back ω) (back κ) m) :
    N.mem a P ∧ Support N a B := by
  obtain ⟨S,sa⟩ := inc.stationary K L Z ZN hw cl wb stat
  obtain ⟨PB,pow⟩ := ZF.exists_powerSet ZN B
  have av := v_subset_mem_l J₀ rank (v_power_mem_l J₀ rank lim bv pow)
    (show N.MemberSubset a PB from fun t ht => (pow t).mpr (sa.2.1 t ht))
  have un := Fs_stationary_d.union_l J₀ ZN hw sa
  have full : Ft_cond_d J₀ ω V a := ⟨av,B,S,un,sa⟩
  refine ⟨?_,un⟩
  cases k with
  | full => exact (carrier a).mpr full
  | countable =>
    refine (carrier a).mpr ⟨full,?_⟩
    intro m hm
    exact inc.countable K L cl wb (sa.2.1 m hm) (size (back m) ((inc.mem m a).mpr hm))

end TransitiveCopy
end UltimateL.CaptureModel
