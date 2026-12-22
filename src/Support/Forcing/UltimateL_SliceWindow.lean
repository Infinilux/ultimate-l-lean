import UltimateL_MeasureWindow
import UltimateL_CaptureConstants

/-! # Stationary ω-cofinal slices are absolute in the high algebra. -/
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
open UltimateL.Prelim
universe u
variable {M : Structure.{u}} {θ A μ U ω η T X S : M.Domain} (z : M.Models ZF)
local notation "K" => ZF.modelsKP z
local notation "I" => kp_pair_l (ZF.modelsKP z)
variable (rank : V_d (kp_pair_l (ZF.modelsKP z)) θ A) (lim : M.IsLimitOrdinal θ)
    (ne : Nonempty {x // M.mem x A})
local notation "N" => rt_model_l A ne
local notation "tr" => v_transitive_l I rank
local notation "J" => rt_pair_l (v_transitive_l I rank) ne (And.left z) (rank_pairs z rank lim)
local notation "win" => rank_window z rank lim

section
variable {𝒞 : OrderedPairConvention} (j : 𝒞.Interpretation M)

set_predicate Cof / cof_m (ω a) in M using j :=
  ⟪∃ E f, Formula.satisfies_isLimitOrdinal_iff(a) ∧ E ⊆ a ∧
    Formula.satisfies_isUnion_iff(a,E) ∧ Formula.satisfies_isInjectionFromTo_iff(f,E,ω)⟫

set_predicate Split / split_m (T ω μ η S) in M using j :=
  ⟪S ∈ T ∧
    (∀ i ∈ η, ∃ B, rd_entry0_sat_l(i,B,S) ∧ oc_stationary_sat_l(μ,B) ∧
      ∀ a ∈ B, Cof(ω,a)) ∧
    ∀ i k B D, rd_entry0_sat_l(i,B,S) → rd_entry0_sat_l(k,D,S) →
      ∀ a ∈ B, a ∈ D → Formula.satisfies_extensionalEq_iff_eq(i,k)⟫
end

include rank lim in
theorem cof_iff (m a : (N).Domain) :
    Cof J m a ↔ Cof I m.val a.val := by
  constructor
  · rintro ⟨E,f,l,ea,ui,inj⟩
    exact ⟨E.val,f.val,(rt_limit_l tr ne K a).mp l,(subset_iff win ne E a).mp ea,
      (rt_union_l tr ne a E).mp ui,
      (rt_injection_l tr ne z.1 (KP.exists_pair K) (rank_pairs z rank lim) f E m).mp inj⟩
  · rintro ⟨E,f,l,ea,ui,inj⟩
    let d : (N).Domain := ⟨E,(win).subset a.property ea⟩
    let g : (N).Domain := ⟨f,fn_mem z win d.property m.property (fn0_of_function_l K inj.1)⟩
    exact ⟨d,g,(rt_limit_l tr ne K a).mpr l,(subset_iff win ne d a).mpr ea,
      (rt_union_l tr ne a d).mpr ui,
      (rt_injection_l tr ne z.1 (KP.exists_pair K) (rank_pairs z rank lim) g d m).mpr inj⟩

theorem cof_true (hw : M.IsOmega ω) (a : M.Domain) :
    Cof I ω a ↔ M.IsCofinality I ω a := by
  rw [ZF.cf_omega_countable_l I z hw]
  exact ⟨fun ⟨e,f,l,ea,u,i⟩ => ⟨e,⟨l,ea,u⟩,f,i⟩,fun ⟨e,⟨l,ea,u⟩,f,i⟩ => ⟨e,f,l,ea,u,i⟩⟩

include rank in
theorem acc_iff (D a : (N).Domain) :
    Oc_acc_d (M := N) D a ↔ Oc_acc_d (M := M) D.val a.val := by
  constructor
  · rintro ⟨⟨q,qa,qd⟩,bd⟩
    refine ⟨⟨q.val,qa,qd⟩,fun b ba => ?_⟩
    obtain ⟨t,ta,bt,td⟩ := bd ⟨b,tr _ a.property _ ba⟩ ba
    exact ⟨t.val,ta,bt,td⟩
  · rintro ⟨⟨q,qa,qd⟩,bd⟩
    refine ⟨⟨⟨q,tr _ a.property _ qa⟩,qa,qd⟩,fun b ba => ?_⟩
    obtain ⟨t,ta,bt,td⟩ := bd b.val ba
    exact ⟨⟨t,tr _ a.property _ ta⟩,ta,bt,td⟩

include rank lim in
theorem club_iff (m D : (N).Domain) :
    Oc_club_d (M := N) m D ↔ Oc_club_d (M := M) m.val D.val := by
  constructor
  · rintro ⟨⟨dm,cl⟩,un⟩
    refine ⟨⟨(subset_iff win ne D m).mp dm,fun a am ac => ?_⟩,fun b bm => ?_⟩
    · let t : (N).Domain := ⟨a,tr _ m.property _ am⟩
      exact cl t am ((acc_iff z rank ne D t).mpr ac)
    · obtain ⟨a,ad,ba⟩ := un ⟨b,tr _ m.property _ bm⟩ bm
      exact ⟨a.val,ad,ba⟩
  · rintro ⟨⟨dm,cl⟩,un⟩
    refine ⟨⟨(subset_iff win ne D m).mpr dm,fun a am ac =>
      cl a.val am ((acc_iff z rank ne D a).mp ac)⟩,fun b bm => ?_⟩
    obtain ⟨a,ad,ba⟩ := un b.val bm
    exact ⟨⟨a,tr _ D.property _ ad⟩,ad,ba⟩

include rank lim in
theorem stationary_iff (m B : (N).Domain) :
    Oc_stationary_d (M := N) m B ↔ Oc_stationary_d (M := M) m.val B.val := by
  constructor
  · rintro ⟨bm,hit⟩
    refine ⟨(subset_iff win ne B m).mp bm,fun D d => ?_⟩
    let t : (N).Domain := ⟨D,(win).subset m.property d.1.1⟩
    obtain ⟨a,ab,ad⟩ := hit t ((club_iff z rank lim ne m t).mpr d)
    exact ⟨a.val,ab,ad⟩
  · rintro ⟨bm,hit⟩
    refine ⟨(subset_iff win ne B m).mpr bm,fun D d => ?_⟩
    obtain ⟨a,ab,ad⟩ := hit D.val ((club_iff z rank lim ne m D).mp d)
    exact ⟨⟨a,tr _ B.property _ ab⟩,ab,ad⟩

theorem entry_inside {F x y : M.Domain} (trA : M.TransitiveSet A)
    (fa : M.mem F A) (e : Rd_entry_d x y F) : M.mem x A ∧ M.mem y A := by
  obtain ⟨p,⟨_,t,_,xy,pp⟩,pf⟩ := e
  have ta := trA _ (trA _ fa _ pf) _ ((pp _).mpr (.inr rfl))
  exact ⟨trA _ ta _ ((xy _).mpr (.inl rfl)),trA _ ta _ ((xy _).mpr (.inr rfl))⟩

include rank lim in
theorem split_iff (t o m e s : (N).Domain) :
    Split J t o m e s ↔ Split I t.val o.val m.val e.val s.val := by
  have read := rt_entry_l tr ne z.1
  constructor
  · rintro ⟨st,get,un⟩
    refine ⟨st,fun i ie => ?_,fun i k B D ib kd a ab ad => ?_⟩
    · let l : (N).Domain := ⟨i,tr _ e.property _ ie⟩
      obtain ⟨B,ib,bs,cb⟩ := get l ie
      refine ⟨B.val,(read _ _ _).mp ib,(stationary_iff z rank lim ne m B).mp bs,fun a ab => ?_⟩
      let b : (N).Domain := ⟨a,tr _ B.property _ ab⟩
      exact (cof_iff z rank lim ne o b).mp (cb b ab)
    · obtain ⟨ia,ba⟩ := entry_inside tr s.property ib
      obtain ⟨ka,da⟩ := entry_inside tr s.property kd
      exact congrArg Subtype.val (un ⟨i,ia⟩ ⟨k,ka⟩ ⟨B,ba⟩ ⟨D,da⟩
        ((read _ _ _).mpr ib) ((read _ _ _).mpr kd) ⟨a,tr _ ba _ ab⟩ ab ad)
  · rintro ⟨st,get,un⟩
    refine ⟨st,fun i ie => ?_,fun i k B D ib kd a ab ad => ?_⟩
    · obtain ⟨B,ib,bs,cb⟩ := get i.val ie
      let b : (N).Domain := ⟨B,(entry_inside tr s.property ib).2⟩
      exact ⟨b,(read _ _ _).mpr ib,(stationary_iff z rank lim ne m b).mpr bs,
        fun a ab => (cof_iff z rank lim ne o a).mpr (cb _ ab)⟩
    · exact Subtype.ext (un i.val k.val B.val D.val ((read _ _ _).mp ib) ((read _ _ _).mp kd)
        a.val ab ad)

omit ne in
include rank lim in
theorem old_split {r : M.Domain → M.Domain → Prop}
    (elem : Elem M r A X) (tx : M.mem T X) (ox : M.mem ω X) (mx : M.mem μ X)
    (ex : M.mem η X) (split : Split I T ω μ η S) :
    ∃ L, M.mem L X ∧ Split I T ω μ η L := by
  let na : Nonempty {x // M.mem x A} := ⟨⟨T,elem.1 _ tx⟩⟩
  let R := rt_model_l A na
  let pair := rt_pair_l tr na z.1 (rank_pairs z rank lim)
  let t : R.Domain := ⟨T,elem.1 _ tx⟩
  let o : R.Domain := ⟨ω,elem.1 _ ox⟩
  let m : R.Domain := ⟨μ,elem.1 _ mx⟩
  let e : R.Domain := ⟨η,elem.1 _ ex⟩
  let ρ : Env R 4 := ⟨push t (push o (push m (fun _ => e))),fun _ => t⟩
  let φ : Formula 1 5 :=
    split_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
  have read s : Formula.satisfies (ρ.push s) φ ↔ Split pair t o m e s :=
    split_sat_l pair (rt_model_ext_l z.1 tr na) ..
  have old i : M.mem (ρ.bound i).val X := by
    refine Fin.cases tx (fun i => ?_) i
    refine Fin.cases ox (fun i => ?_) i
    refine Fin.cases mx (fun _ => ex) i
  let s : R.Domain := ⟨S,tr _ t.property _ split.1⟩
  obtain ⟨L,lx,h⟩ := elem.witness (rt_presents na) φ (by simp -implicitDefEqProofs [φ]) ρ old
    ⟨s,(read s).mpr ((split_iff z rank lim na t o m e s).mpr split)⟩
  exact ⟨L.val,lx,(split_iff z rank lim na t o m e L).mp ((read L).mp h)⟩

theorem make_split (C : M.Models ZFC) (w : Window M T)
    (hw : M.IsOmega ω) (wm : M.mem ω μ) (mt : M.mem μ T) (em : M.mem η μ)
    (reg : M.IsRegularCardinal I μ) :
    ∃ S, Split I T ω μ η S := by
  obtain ⟨L,P,pow,fn,all,un⟩ := Slices.split C hw wm reg em
  refine ⟨L,fn_mem z w (w.transitive _ mt _ em) (w.power mt pow) fn,?_,
    fun i k B D ib kd a => un i k B D a ib kd⟩
  intro i ie
  obtain ⟨B,_,ib⟩ := fn.2.1 i ie
  obtain ⟨st,cf⟩ := all i B ib
  exact ⟨B,ib,st,fun a ab => (cof_true z hw a).mpr (cf a ab)⟩

end UltimateL.MeasureStep
