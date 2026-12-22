import UltimateL_WoodinSteelMatchedSchedule

/-! # Internal directed table of original bounded tower generics

The tower rank test is computed in the ground, then its checked relation
is read in the common ambient model. In particular no invariance of
V_κ under the common collapse is assumed. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable (c : Sealing.Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
variable {a : CountablePresentation c.C w.order w.generic} {R Γ : E.Domain}
variable (d : SteelMatchedSchedule c w a R Γ)

private theorem cut_table :
    ∃ T : c.M.Domain, ∀ (k : TowerCut c w) p, w.J p →
      (Rd_entry_d k.κ p T ↔ c.M.mem p k.Q) := by
  obtain ⟨B,b⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) c.δ w.P
  let δ := c.δ
  let P := w.P
  have z := Z
  obtainₛ T,_rel,tr := ⟪κ, p ∈ B | κ ∈ δ ∧ p ∈ P ∧ ∃ V, v_sat_l(κ,V) ∧ p ∈ V⟫ using I
  refine ⟨T,fun k p gp => ?_⟩
  have pP := (w.generic.proper p gp).1
  have cond := (w.carrier p).mp pP
  constructor
  · intro edge
    obtain ⟨_,_,_,_,V,rank,hV⟩ := (tr k.κ p).mp edge
    obtain rfl := ZF.v_unique_l I Z rank k.rank
    exact (k.carrier p).mpr ⟨⟨hV,cond.1.2⟩,cond.2⟩
  · intro h
    exact (tr _ _).mpr ⟨(b _).mpr (.inl k.lt),(b _).mpr (.inr pP),k.lt,pP,
      k.V,k.rank,((k.carrier p).mp h).1.1⟩

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A single native graph indexed by the full (possibly nonstandard) ω
of the common model. Its rows are the actual original generic
restrictions, it is increasing, and its native union equals G. -/
theorem steel_internal_restriction_table :
    ∃ f B : d.chart.Domain,
      d.chart.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP d.model)) f (d.l.map (a.e.map c.w)) B ∧
      (∀ L, d.chart.mem L B ↔ ∃ i, Rd_entry_d i L f) ∧
      d.chart.IsUnionOf d.G B ∧
      (∀ i κ L, Rd_entry_d i κ d.η → Rd_entry_d i L f →
        ∀ k : TowerCut c w, d.l.map (a.e.map k.κ) = κ →
          ∀ x, d.chart.mem x L ↔ ∃ p, w.J p ∧ c.M.mem p k.Q ∧ d.l.map (a.e.map p) = x) ∧
      ∀ i j L P, d.chart.mem i j → Rd_entry_d i L f → Rd_entry_d j P f → d.chart.MemberSubset L P := by
  let z := d.model
  let F := d.chart
  let j := a.e.composed d.l
  let ω := j.map c.w
  let H := d.G
  let η := d.η
  let J := kp_pair_l (ZF.modelsKP z)
  obtain ⟨T,readT⟩ := cut_table c w
  let T' := j.map T
  have copy := image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP Z)) z.1
  obtainₛ B,br,f,fn,read := ⟪i ∈ ω ↦ L | ∀ x, x ∈ L ↔
    x ∈ H ∧ ∃ κ, rd_entry0_sat_l(i,κ,η) ∧ rd_entry0_sat_l(κ,x,T')⟫ using J
  case total =>
    intro i _
    obtainₛ L,lr := ⟪x ∈ H | ∃ κ, rd_entry0_sat_l(i,κ,η) ∧ rd_entry0_sat_l(κ,x,T')⟫ using J
    exact ⟨L,lr⟩
  case unique =>
    intro i _ L P lr pr
    exact z.1.eq_of_same_members L P fun x => (lr x).trans (pr x).symm
  have range (L) : F.mem L B ↔ ∃ i, Rd_entry_d i L f := by
    exact (br L).trans ⟨fun ⟨i,hi,v⟩ => ⟨i,(read i L).mpr ⟨hi,v⟩⟩,
      fun ⟨i,il⟩ => ⟨i,(read _ _).mp il⟩⟩
  have law {i κ L : F.Domain} (ik : Rd_entry_d i κ η) (il : Rd_entry_d i L f)
      (k : TowerCut c w) (eq : j.map k.κ = κ) (x) :
      F.mem x L ↔ ∃ p, w.J p ∧ c.M.mem p k.Q ∧ j.map p = x := by
    rw [← eq] at ik
    constructor
    · intro h
      obtain ⟨hx,β,ib,bx⟩ := (((read _ _).mp il).2 x).mp h
      obtain rfl := d.schedule.1.2 i _ _ ik ib
      obtain ⟨p,gp,rfl⟩ := (d.genericSet _).mp hx
      exact ⟨p,gp,(readT k p gp).mp ((copy k.κ p T).mpr bx),rfl⟩
    · rintro ⟨p,gp,pk,rfl⟩
      exact (((read _ _).mp il).2 _).mpr
        ⟨(d.genericSet _).mpr ⟨p,gp,rfl⟩,_,ik,(copy _ _ T).mp ((readT k p gp).mpr pk)⟩
  refine ⟨f,B,fn,range,?_,fun _ _ _ ik il k eq => law ik il k eq,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨p,gp,rfl⟩ := (d.genericSet _).mp hx
      obtain ⟨i,β,ib,has⟩ := d.cover p gp
      obtain ⟨k,kb⟩ := d.good i β ib
      obtain ⟨L,LB,il⟩ := fn.2.2 i (d.schedule.input_mem_of_pairMember ib)
      exact ⟨L,LB,(law ib il k kb _).mpr ⟨p,gp,has k kb,rfl⟩⟩
    · rintro ⟨L,LB,xL⟩
      obtain ⟨i,il⟩ := (range L).mp LB
      exact ((((read _ _).mp il).2 _).mp xL).1
  · intro i m L P im il mp x xL
    have iw := fn.input_mem_of_pairMember il
    have mw := fn.input_mem_of_pairMember mp
    obtain ⟨β,_,ib⟩ := d.schedule.2.2 i iw
    obtain ⟨γ,_,mg⟩ := d.schedule.2.2 m mw
    obtain ⟨k,kb⟩ := d.good i β ib
    obtain ⟨t,tg⟩ := d.good m γ mg
    have bg := d.cofinal.2.1.2 i iw m mw im β γ ib mg
    rw [← kb,← tg] at bg
    have kt := ZF.v_mem_l I Z k.rank t.rank (j.mem.mp bg)
    obtain ⟨p,gp,pk,rfl⟩ := (law ib il k kb x).mp xL
    have cond := (k.carrier p).mp pk
    have pt := (t.carrier p).mpr ⟨⟨(v_transitive_l I t.rank) _ kt p cond.1.1,cond.1.2⟩,cond.2⟩
    exact (law mg mp t tg _).mpr ⟨p,gp,pt,rfl⟩

#print axioms steel_internal_restriction_table
end UltimateL.Intro.WeakCollapse
