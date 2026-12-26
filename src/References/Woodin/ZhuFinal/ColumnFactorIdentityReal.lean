import ColumnFactorBaireValue
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

include ZE in
theorem factor_real_equal (e : FullMap M E) {w X : M.Domain} {H Q h B a r : E.Domain}
    (_read : FactorCollapseRead e X H Q h B)
    (ar : Fn0_d (e.map w) (e.map w) a)
    (rr : Fn0_d (e.map w) (e.map w) r)
    (digs : ∀n v,M.mem n w→M.mem v w→(Rd_entry_d (e.map n) (e.map v) a ↔ Rd_entry_d (e.map n) (e.map v) r)) : a=r := by
  apply (fn0_function_l KE ar).1.1.eq_of_pairMember_iff ZE.1 (fn0_function_l KE rr).1.1
  intro n v
  constructor
  · intro nv
    obtain ⟨i,iw,rfl⟩ := (e.full w n).mp (ar.bound_l nv).1
    obtain ⟨j,jw,rfl⟩ := (e.full w v).mp (ar.bound_l nv).2
    exact (digs i j iw jw).mp nv
  · intro nv
    obtain ⟨i,iw,rfl⟩ := (e.full w n).mp (rr.bound_l nv).1
    obtain ⟨j,jw,rfl⟩ := (e.full w v).mp (rr.bound_l nv).2
    exact (digs i j iw jw).mpr nv

include ZE in
theorem factor_identity_real (e : FullMap M E) {w R S P L X f : M.Domain} {H Q h B a r : E.Domain}
    (_real : Baire_d J w R)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (id : ∀x y,Rd_entry_d x y f ↔ M.mem x R ∧ y=x)
    (read : FactorCollapseRead e X H Q h B)
    (ar : Fn0_d (e.map w) (e.map w) a)
    (digits : ∀ n v,M.mem n w → M.mem v w →
      (Rd_entry_d (e.map n) (e.map v) a ↔ GroundLarge (fun q=>E.mem (e.map q) H)
          (fun x=>∃ y,Rd_entry_d x y f ∧ Rd_entry_d n v y)))
    (rr : E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (rd : ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
        ∃ p,E.mem (e.map p) H ∧ ∀ x,M.mem x p → Rd_entry_d n v x) : a=r := by
  apply factor_real_equal ZE e read ar (fn0_of_function_l KE rr)
  intro n v nw vw
  refine (digits n v nw vw).trans ((large_truth_congr
    (fun p pg=>((pc p).mp (gen.proper p pg).1).1) (fun x xr=>?_)).trans
    ((rd n v).trans (and_iff_right nw)).symm)
  constructor
  · rintro ⟨y,xy,dig⟩
    exact ((id x y).mp xy).2 ▸ dig
  · intro dig
    exact ⟨x,(id x x).mpr ⟨xr,rfl⟩,dig⟩

#print axioms factor_identity_real
end UltimateL.RouteCol
