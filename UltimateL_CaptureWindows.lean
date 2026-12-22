import UltimateL_CaptureExact
import UltimateL_PrelimNamed

/-!
# Deriving the rank windows of Lemma 2.6

If B = V_(α+ω), α is a nonzero limit and B ∈ X, then the levels
V_(α+n) also belong to X, even if α itself is not named. The base
V_α is characterized inside B as the largest U whose every element
belongs to another element of U. A finite downward induction removes
any finite tail of power sets from such a U.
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


variable {α β γ θ i p L : M.Domain}

def NoTop (M : Structure.{u}) (U : M.Domain) : Prop :=
  ∀ x, M.mem x U → ∃ y, M.mem y U ∧ M.mem x y

def noTopF (j : Fin n) : Form n :=
  .neg (.ex (.conj (.mem 0 j.succ)
    (.neg (.ex (.conj (.mem 0 j.succ.succ) (.mem 1 0))))))

def subF (i j : Fin n) : Form n :=
  .neg (.ex (.conj (.mem 0 i.succ) (.neg (.mem 0 j.succ))))

theorem noTopF_sat (tr : M.TransitiveSet A) (v : Fin n → M.Domain)
    (j : Fin n) (ja : M.mem (v j) A) :
    Sat M r A (noTopF j) v ↔ NoTop M (v j) := by
  simp only [noTopF,Sat,push_zero,push_succ]
  constructor
  · intro h x hx
    apply Classical.byContradiction
    intro no
    exact h ⟨x,tr _ ja _ hx,hx,fun ⟨y,_,hy,xy⟩ => no ⟨y,hy,xy⟩⟩
  · rintro h ⟨x,_,hx,no⟩
    obtain ⟨y,hy,xy⟩ := h _ hx
    exact no ⟨y,tr _ ja y hy,hy,xy⟩

theorem subF_sat (tr : M.TransitiveSet A) (v : Fin n → M.Domain)
    (i j : Fin n) (ia : M.mem (v i) A) :
    Sat M r A (subF i j) v ↔ Sub M (v i) (v j) := by
  simp only [subF,Sat,push_zero,push_succ]
  exact ⟨fun h x hx => Classical.byContradiction (fun no => h ⟨x,tr _ ia _ hx,hx,no⟩),
    fun h ⟨x,_,hx,no⟩ => no (h x hx)⟩

theorem greatest_mem (K : M.Models KP) (tr : M.TransitiveSet A) (e : Elem M r A X)
    (bx : M.mem B X) (lb : M.mem L B) (nt : NoTop M L)
    (max : ∀ U, M.mem U B → NoTop M U → Sub M U L) : M.mem L X := by
  have ba := e.1 _ bx
  have la := tr _ ba _ lb
  let φ : Form 2 := .conj (.mem 0 1) (.conj (noTopF 0)
    (.neg (.ex (.conj (.mem 0 2) (.conj (noTopF 0) (.neg (subF 0 1)))))))
  let v (z : M.Domain) := push z (fun _ : Fin 1 => B)
  refine mem_of_definable e ⟨1,φ,fun _ => B,fun _ => bx,la,?_,?_⟩
  · refine ⟨lb,(noTopF_sat tr (v L) 0 la).mpr nt,?_⟩
    rintro ⟨u,ua,ub,un,no⟩
    exact no ((subF_sat tr (push u (v L)) 0 1 ua).mpr
      (max _ ub ((noTopF_sat tr (push u (v L)) 0 ua).mp un)))
  · rintro u ua ⟨ub,un,all⟩
    have ul := max u ub ((noTopF_sat tr (v u) 0 ua).mp un)
    have lu : Sub M L u := by
      apply Classical.byContradiction
      intro no
      exact all ⟨L,la,lb,(noTopF_sat tr (push L (v u)) 0 la).mpr nt,
        fun h => no ((subF_sat tr (push L (v u)) 0 1 la).mp h)⟩
    exact K.1.eq_of_same_members _ _ (fun x => ⟨ul x,lu x⟩)

theorem power_mem (K : M.Models KP) (tr : M.TransitiveSet A) (e : Elem M r A X)
    (ux : M.mem U X) (pa : M.mem p A) (pow : M.IsPowerSetOf p U) : M.mem p X := by
  have member : Presented M r A X (fun v : Fin 2 → M.Domain => M.mem (v 0) (v 1)) :=
    Presented.ofSat (M := M) (r := r) (A := A) (X := X) (.mem 0 1 : Form 2)
  have sub := (Presented.ofSat (M := M) (r := r) (A := A) (X := X)
    (subF 1 0 : Form 3)).specialize ux
  have code := (member.equiv sub).all
  have read (y t : M.Domain) (ta : M.mem t A) :=
    subF_sat (r := r) tr (push U (push t (fun _ : Fin 1 => y))) 1 0 ta
  refine mem_of_definable e (code.unique_value pa ?_ ?_)
  · intro t ta
    exact (pow t).trans (read p t ta).symm
  · intro z za eq
    apply K.1.eq_of_same_members
    intro t
    by_cases h : M.mem t A
    · exact (eq t h).trans ((read z t h).trans (pow t).symm)
    · exact ⟨fun tz => (h (tr _ za t tz)).elim,fun tp => (h (tr _ pa t tp)).elim⟩

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem finite_level (Z : M.Models ZF) (hw : M.IsOmega ω)
    (tr : M.TransitiveSet A) (e : Elem M r A X)
    (base : V_d I α L) (num : Num_d n i) (add : M.IsOrdinalAddition I γ α i)
    (vr : V_d I γ R) (ra : M.mem R A) :
    (∀ U, NoTop M U → Sub M U R → Sub M U L) ∧
    (M.mem L X → M.mem R X) := by
  induction n generalizing i γ R with
  | zero =>
    rw [Num_d] at num
    have eq := (ZF.ordinalAddition_zero_iff Z I num).mp add
    subst γ
    have eq := ZF.v_unique_l I Z base vr
    subst R
    exact ⟨fun _ _ h => h,id⟩
  | succ n ih =>
    rw [Num_d] at num
    obtain ⟨m,nm,im⟩ := num
    have om := (hw.isOrdinal (ZF.modelsKP Z)).mem (num_mem_l Z.1 hw nm)
    obtain ⟨μ,prev,succ⟩ := (ZF.ordinalAddition_successor_iff Z I om im).mp add
    obtain ⟨D,vd⟩ := ZF.v_exists_l I Z
      (ZF.ordinalAddition_isOrdinal Z I (v_ordinal_l _ base) om prev)
    have pow := ZF.v_successor_l I Z vd vr succ
    have dr := (pow D).mpr (Sub.refl _ _)
    obtain ⟨below,inX⟩ := ih nm prev vd (tr _ ra _ dr)
    refine ⟨?_,fun lx => power_mem (ZF.modelsKP Z) tr e (inX lx) ra pow⟩
    intro U nt ur
    apply below _ nt
    intro x hx
    obtain ⟨y,hy,xy⟩ := nt _ hx
    exact (pow _).mp (ur _ hy) x xy

theorem limit_no_top (Z : M.Models ZF) (base : V_d I α L)
    (lim : M.IsLimitOrdinal α) : NoTop M L := by
  intro x xl
  obtain ⟨β,V,ha,vv,xv⟩ := (ZF.v_limit_mem_l I Z base lim.2.2 x).mp xl
  exact ⟨V,ZF.v_mem_l I Z vv base ha,xv⟩

theorem omega_cofinal (Z : M.Models ZF) (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (tr : M.TransitiveSet A) (e : Elem M r A X) (bx : M.mem B X)
    (lim : M.IsLimitOrdinal α) (add : M.IsOrdinalAddition I β α ω)
    (rank : V_d I β B) :
    ∀ p, M.mem p B → ∃ U, M.mem U X ∧ M.mem U B ∧ M.mem p U := by
  have ba := e.1 _ bx
  obtain ⟨L,vl⟩ := ZF.v_exists_l I Z lim.1
  obtain ⟨ab,lb⟩ := add_omega_limit I Z hw lim.1 add
  obtain ⟨F,read,un⟩ := (ZF.ordinalAddition_limit_iff Z I
    (hw.isLimitOrdinal (ZF.modelsKP Z))).mp add
  have covers (p : M.Domain) (pb : M.mem p B) :
      ∃ U, M.mem U B ∧ M.mem p U ∧ M.TransitiveSet U ∧ (∀ Y, NoTop M Y → Sub M Y U → Sub M Y L) ∧
        (M.mem L X → M.mem U X) := by
    obtain ⟨η,V,eb,vv,pv⟩ := (ZF.v_limit_mem_l I Z rank lb.2.2 _).mp pb
    obtain ⟨γ,gf,eg⟩ := (un η).mp eb
    obtain ⟨i,iw,sum⟩ := (read γ).mp gf
    obtain ⟨n,ni⟩ := std i iw
    have gb := (ZF.ordinalAddition_mem_iff Z I (hw.isOrdinal (ZF.modelsKP Z)) add).mpr
      (.inr ⟨i,iw,sum⟩)
    obtain ⟨U,vu⟩ := ZF.v_exists_l I Z (lb.1.mem gb)
    have ub := ZF.v_mem_l I Z vu rank gb
    have pu := v_transitive_l I vu V (ZF.v_mem_l I Z vv vu eg) p pv
    exact ⟨U,ub,pu,v_transitive_l I vu,finite_level I Z hw tr e vl ni sum vu (tr _ ba _ ub)⟩
  have lx : M.mem L X := by
    apply greatest_mem (ZF.modelsKP Z) tr e bx (ZF.v_mem_l I Z vl rank ab)
      (limit_no_top I Z vl lim)
    intro U ub nt
    obtain ⟨H,_,uh,ht,below,_⟩ := covers U ub
    exact below _ nt (ht U uh)
  intro p hp
  obtain ⟨U,ub,pu,_,_,inX⟩ := covers p hp
  exact ⟨U,inX lx,ub,pu⟩

variable (C : M.Models ZFC) {a : Parameters M} {J : M.Domain}
local notation "Z₀" => ZFC.models_zf_l C
local notation "I₀" => kp_pair_l (ZF.modelsKP Z₀)

theorem named_windows (std : Omega_std_d a.omega)
    (data : a.RankData I₀) (hx : a.HighCond I₀ X) : Windows M X a.low a.low := by
  have d1 := data.lamSucc.1.1.transitive _ data.lamSucc.2.1 _ data.deltaLam
  have d2 := data.lamSuccSucc.1.1.transitive _ data.lamSuccSucc.2.1 _ d1
  have w2 := data.lamSuccSucc.1.1.transitive _ d2 _ data.above
  have hw := data.towerData.omega
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z₀ I₀ hw (ZF.omega_cardinal_l I₀ Z₀ hw)
    ⟨data.lamSuccSucc.1, ZF.exists_inclusionInjection Z₀ I₀
      (data.lamSuccSucc.1.1.transitive _ w2)⟩
  exact limit_windows Z₀ data.lowRank (omega_cofinal I₀ Z₀ hw std
    (v_transitive_l I₀ data.highRank) hx.1 (hx.named_low data) lim data.lowSum data.lowRank)

/-- The lifting clause of 2.6 for the actual named algebras. Apart
from the data in Notation 2.3 the only hypotheses are the ZFC model
and its external ω-standardness. -/
theorem named_exact_lift (std : Omega_std_d a.omega) (data : a.Data I₀)
    (hx : a.HighCond I₀ X) (hy : a.LowCond I₀ Y) (tr : Trace M X a.low J)
    (ey : EndExt M a.delta (V_d I₀) Y J) :
    ∃ H, a.HighCond I₀ H ∧ EndExt M a.delta (V_d I₀) H X ∧ Trace M H a.low Y := by
  obtain ⟨W,_,_,p⟩ := (Parameters.Data.posets C data).2
  have h := data.toRankData
  have ba := h.low_sub Z₀
  have lb := (add_omega_limit I₀ Z₀ p.isOmega h.lamSuccSucc.1.1 h.lowSum).2
  have agree := p.agrees
  have low : Agree M a.low a.relation (fun x y => Rd_entry_d x y W) :=
    fun x hx y hy => agree x (ba _ hx) y (ba _ hy)
  obtain ⟨H,hh,eh,th⟩ := dcl_projection_lift (C := C) (names := a.highNames)
    (smaller := a.lowNames) p.isOmega std h.above h.regular.isCardinal h.lowRank
    (h.delta_low Z₀) ba h.highRank p.limit lb p.coded p.well
    ⟨hx.1.agree agree,hx.2⟩ ⟨hy.1.agree low,hy.2⟩ tr ey (named_windows C std h hx)
  exact ⟨H,⟨hh.1.agree (fun x hx y hy => (agree x hx y hy).symm),hh.2⟩,eh,th⟩

/-- Lemma 2.6: a total representative of the trace projection, the
carrier and order properties, and exact lifting of arbitrary stronger
low conditions. Neither a Skolem graph nor extra rank bounds are assumed. -/
theorem named_lemma_2_6 (std : Omega_std_d a.omega) (data : a.Data I₀) :
    ∃ π : M.Domain → M.Domain,
      (∀ X, Trace M X a.low (π X)) ∧
      (∀ X, a.HighCond I₀ X → a.LowCond I₀ (π X)) ∧
      (∀ X Y, EndExt M a.delta (V_d I₀) Y X → EndExt M a.delta (V_d I₀) (π Y) (π X)) ∧
      (∀ X Y, a.HighCond I₀ X → a.LowCond I₀ Y → EndExt M a.delta (V_d I₀) Y (π X) →
        ∃ H, a.HighCond I₀ H ∧ EndExt M a.delta (V_d I₀) H X ∧ π H = Y) := by
  obtain ⟨π,tr⟩ := Classical.axiomOfChoice
    (fun X => KP.intersection_exists_d (ZF.modelsKP Z₀) X a.low)
  refine ⟨π,tr,fun X hx => hx.project data.toRankData Z₀ (tr X),
    fun X Y h => h.restrict (tr X) (tr Y),?_⟩
  intro X Y hx hy ey
  obtain ⟨H,hh,eh,th⟩ := named_exact_lift C std data hx hy (tr X) ey
  exact ⟨H,hh,eh,Trace.unique (tr H) th (ZFC.models_zf_l C).1⟩

end UltimateL.CaptureModel
