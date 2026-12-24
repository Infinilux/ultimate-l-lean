import UBScaleCrossProjection
import UBScaleFixedTower
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! An inner model's actual ordinal quotient chart becomes a restricted
chart under a member-full inclusion. No claim that the inner model has
all functions or all subsets of its domain in the outer universe. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N : Structure.{u}} (Z : M.Models ZF) (W : N.Models ZF)
variable (e : CheckedMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "K" => ZF.modelsKP Z
local_alias "L" => ZF.modelsKP W
local_alias "i" => e.map

include Z W in
theorem checked_rd_iff (a b F : M.Domain) :
    Rd_entry_d a b F ↔ Rd_entry_d (i a) (i b) (i F) :=
  image_entry_iff_l i e.inj e.full (KP.exists_pair K) W.1 a b F

include Z W in
theorem checked_ordinal (a : M.Domain) : M.IsOrdinal a ↔ N.IsOrdinal (i a) := by
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  exact (KP.ord0_sat_l K ρ .newest).symm.trans
    ((delta0_image_l i e.inj e.full (KP.ord0_delta_l .newest) ρ).trans
      (KP.ord0_sat_l L (image_env_l i ρ) .newest))

include Z W in
theorem checked_function {D θ f : M.Domain} (fn : M.IsSetFunctionFromTo I f D θ) :
    N.IsSetFunctionFromTo J (i f) (i D) (i θ) :=
  image_function_l (hEN:=W.1) (hPN:=KP.exists_pair L) i e.inj e.full fn

include Z W in
theorem checked_rp_eq (θ U f g : M.Domain) :
    Internal.Rp_eq_d θ U f g ↔ Internal.Rp_eq_d (i θ) (i U) (i f) (i g) := by
  constructor
  · rintro ⟨A,au,read⟩
    refine ⟨i A,e.mem.mpr au,?_⟩
    intro x xa
    obtain ⟨v,va,rfl⟩ := (e.full A x).mp xa
    obtain ⟨b,bt,vf,vg⟩ := read v va
    exact ⟨i b,e.mem.mpr bt,(checked_rd_iff Z W e v b f).mp vf,(checked_rd_iff Z W e v b g).mp vg⟩
  · rintro ⟨A,au,read⟩
    obtain ⟨B,bu,rfl⟩ := (e.full U A).mp au
    refine ⟨B,bu,?_⟩
    intro v vb
    obtain ⟨b,bt,vf,vg⟩ := read (i v) (e.mem.mpr vb)
    obtain ⟨c,ct,rfl⟩ := (e.full θ b).mp bt
    exact ⟨c,ct,(checked_rd_iff Z W e v c f).mpr vf,(checked_rd_iff Z W e v c g).mpr vg⟩

include Z W in
theorem checked_rq_point (θ f g a : M.Domain) :
    Rq_point_d θ f g a ↔ Rq_point_d (i θ) (i f) (i g) (i a) := by
  constructor
  · rintro ⟨b,bt,c,ct,ab,ac,bc⟩
    exact ⟨i b,e.mem.mpr bt,i c,e.mem.mpr ct,(checked_rd_iff Z W e a b f).mp ab,
      (checked_rd_iff Z W e a c g).mp ac,e.mem.mpr bc⟩
  · rintro ⟨b,bt,c,ct,ab,ac,bc⟩
    obtain ⟨d,dt,rfl⟩ := (e.full θ b).mp bt
    obtain ⟨v,vt,rfl⟩ := (e.full θ c).mp ct
    exact ⟨d,dt,v,vt,(checked_rd_iff Z W e a d f).mpr ab,
      (checked_rd_iff Z W e a v g).mpr ac,e.mem.mp bc⟩

include Z W in
theorem checked_rq_lt (θ U f g : M.Domain) :
    (∃ A, M.mem A U ∧ ∀ a, M.mem a A → Rq_point_d θ f g a) ↔
      ∃ B, N.mem B (i U) ∧ ∀ b, N.mem b B → Rq_point_d (i θ) (i f) (i g) b := by
  constructor
  · rintro ⟨A,au,read⟩
    refine ⟨i A,e.mem.mpr au,?_⟩
    intro b ba
    obtain ⟨a,aa,rfl⟩ := (e.full A b).mp ba
    exact (checked_rq_point Z W e θ f g a).mp (read a aa)
  · rintro ⟨B,bu,read⟩
    obtain ⟨A,au,rfl⟩ := (e.full U B).mp bu
    exact ⟨A,au,fun a aa => (checked_rq_point Z W e θ f g a).mpr (read (i a) (e.mem.mpr aa))⟩

include Z W in
theorem RestrictedRankChart.checked_image {D θ U G α q : M.Domain}
    (chart : RestrictedRankChart Z D θ U G α q) :
    RestrictedRankChart W (i D) (i θ) (i U) (i G) (i α) (i q) := by
  have func := checked_function Z W e chart.rank
  refine ⟨?_,(checked_ordinal Z W e α).mp chart.ordinal,func,?_,?_⟩
  · intro f fg
    obtain ⟨h,hg,rfl⟩ := (e.full G f).mp fg
    exact fn0_of_function_l L (checked_function Z W e (fn0_function_l K (chart.values h hg)))
  · intro a aa
    obtain ⟨b,bb,rfl⟩ := (e.full α a).mp aa
    obtain ⟨f,fg,fb⟩ := chart.onto b bb
    exact ⟨i f,e.mem.mpr fg,(checked_rd_iff Z W e f b q).mp fb⟩
  · intro f g a b fa gb
    obtain ⟨f₀,fg,rfl⟩ := (e.full G f).mp (func.input_mem_of_pairMember fa)
    obtain ⟨g₀,gg,rfl⟩ := (e.full G g).mp (func.input_mem_of_pairMember gb)
    obtain ⟨a₀,aa,rfl⟩ := (e.full α a).mp (func.output_mem_of_pairMember fa)
    obtain ⟨b₀,bb,rfl⟩ := (e.full α b).mp (func.output_mem_of_pairMember gb)
    have law := chart.read f₀ g₀ a₀ b₀ ((checked_rd_iff Z W e f₀ a₀ q).mpr fa)
      ((checked_rd_iff Z W e g₀ b₀ q).mpr gb)
    exact ⟨(⟨fun eq => e.inj eq,congrArg i⟩ : i a₀=i b₀ ↔ a₀=b₀).trans
      (law.1.trans (checked_rp_eq Z W e θ U f₀ g₀)),e.mem.trans
      (law.2.trans (checked_rq_lt Z W e θ U f₀ g₀))⟩

#print axioms checked_rp_eq
#print axioms checked_rq_lt
#print axioms RestrictedRankChart.checked_image
end UltimateL.HODSeat.UBScaleSource
