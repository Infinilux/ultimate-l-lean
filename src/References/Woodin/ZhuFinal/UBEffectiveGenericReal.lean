import UBEffectiveAnalyticGeneric
import ColumnZhuCountableCover
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

variable {E : Structure.{0}} (ZE : E.Models ZF)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "KE" => ZF.modelsKP ZE

/-- The actual generic real in the extension is an internal function
with exactly the digits decided by members of the positive generic. -/
theorem eff_positive_generic_real (e : FullMap M E) {w R D b C U P L : M.Domain} {H : E.Domain}
    (real : Baire_d J w R) (B:ZhuDegreeData Z R D b C) (ul:Maximal_d (ℳ:=M) D U) (cc:Cc_d w D U) (cone:ZhuConeMeasure (M:=M) D C U)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ ZhuPositive (M:=M) b D C p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (hsub : E.MemberSubset H (e.map P))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H)) :
    ∃ r,E.IsSetFunctionFromTo JE r (e.map w) (e.map w) ∧
      ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
        ∃ p,E.mem (e.map p) H ∧ ∀ x,M.mem x p → Rd_entry_d n v x := by
  let w' := e.map w
  have ent n v x : Rd_entry_d n v x ↔ Rd_entry_d (e.map n) (e.map v) (e.map x) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 n v x
  have inhab {p} (pp : M.mem p P) : ∃ x,M.mem x R ∧ M.mem x p := by
    obtain ⟨d,dd⟩:=B.nonempty
    obtain ⟨x,xp,_,_,_,_⟩:=((pc p).mp pp).2 d dd
    exact ⟨x,((pc p).mp pp).1 x xp,xp⟩
  have vote {n v p : M.Domain} :
      (∀ x,M.mem x p → Rd_entry_d n v x) ↔
      (∀ x,E.mem x (e.map p) → Rd_entry_d (e.map n) (e.map v) x) := by
    constructor
    · intro law x xp
      obtain ⟨x0,x0p,rfl⟩ := (e.full p x).mp xp
      exact (ent n v x0).mp (law x0 x0p)
    · intro law x xp
      exact (ent n v x).mpr (law (e.map x) (e.mem.mpr xp))
  obtainₛ (point) r,rf,read := ⟪n ∈ w' ↦ v ∈ w' | ∃ p ∈ H,∀ x ∈ p,rd_entry0_sat_l(n,v,x)⟫ using JE
  case value =>
    intro n nw
    obtain ⟨n0,n0w,en⟩ := (e.full w n).mp nw
    subst n
    obtain ⟨p0,p0g⟩:=gen.inhabited
    obtainₛ V,uv:=⟪R ∪ w⟫
    obtainₛ F,frel,fr:=⟪x,v∈V | rd_entry0_sat_l(n0,v,x)⟫ using J
    obtain ⟨v,vw,p,ph,hit0⟩:=zhu_generic_countable_section Z B ul cc cone pc order gen p0g
      (f:=F) (fun x xp=>by
        have xr:=((pc p0).mp (gen.proper p0 p0g).1).1 x xp
        obtain ⟨v,vw,nv⟩:=((real.2 x).mp xr).2.2 n0 n0w
        exact ⟨v,vw,(fr x v).mpr ⟨(uv x).mpr (.inl xr),(uv v).mpr (.inr vw),nv⟩⟩)
    have hit x (xp:M.mem x p):Rd_entry_d n0 v x:=((fr x v).mp (hit0 x xp)).2.2
    refine ⟨e.map v,e.mem.mpr vw,⟨e.map p,ph,vote.mp hit⟩,?_⟩
    rintro u ⟨q,qh,qhit⟩
    obtain ⟨q0,q0P,eq⟩ := (e.full P q).mp (hsub q qh)
    subst q
    obtain ⟨s,sh,sp,sq⟩ := gen.directed p q0 ph qh
    obtain ⟨x,xr,xs⟩ := inhab (gen.proper s sh).1
    have oldv := (ent n0 v x).mp (hit x (((order s p).mp sp).2.2 x xs))
    have newu := qhit (e.map x) (e.mem.mpr (((order s q0).mp sq).2.2 x xs))
    have f := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full ((real.2 x).mp xr)
    exact f.1.2 _ _ _ oldv newu
  refine ⟨r,rf,?_⟩
  intro n v
  refine (read _ _).trans ?_
  constructor
  · rintro ⟨nw,p,ph,law⟩
    obtain ⟨p0,p0P,rfl⟩ := (e.full P p).mp (hsub p ph)
    exact ⟨e.mem.mp nw,p0,ph,vote.mpr law⟩
  · rintro ⟨nw,p,ph,law⟩
    exact ⟨e.mem.mpr nw,e.map p,ph,vote.mp law⟩

#print axioms eff_positive_generic_real
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
