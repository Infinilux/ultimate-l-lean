import ColumnStrongColumnFinal
import UBVopenkaHartogsColumn
import UBRelativeDeltaExact
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private abbrev PredModel (P : M.Domain → Prop) (h : Nonempty {a // P a}) : Structure.{0} :=
  ⟨{a // P a},h,fun a b=>M.mem a.val b.val⟩

private theorem move_native_strong_column (A B : M.Domain → Prop)
    (ha : Nonempty {a // A a}) (hb : Nonempty {a // B a})
    (ZA : (PredModel A ha).Models ZF) (ZB : (PredModel B hb).Models ZF)
    (eq : A=B) {u κ : (PredModel A ha).Domain}
    (uw : (PredModel A ha).IsOmega u) (uk : (PredModel A ha).mem u κ)
    (sc : (PredModel A ha).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP ZA)) κ)
    (lc : (PredModel A ha).IsLimitCardinal (kp_pair_l (ZF.modelsKP ZA)) κ) :
    ∃ u' κ' : (PredModel B hb).Domain,u'.val=u.val ∧ κ'.val=κ.val ∧
      (PredModel B hb).IsOmega u' ∧ (PredModel B hb).mem u' κ' ∧
      (PredModel B hb).IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP ZB)) κ' ∧
      (PredModel B hb).IsLimitCardinal (kp_pair_l (ZF.modelsKP ZB)) κ' := by
  subst B
  exact ⟨u,κ,rfl,rfl,uw,uk,sc,lc⟩

include Z in
theorem strong_column_degree_factor {w R S P x d : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R) (deg : RelDegree R S x d)
    (col : RelativeStrongLimitColumn Z S P x) : VpStrongColumn Z S P x d := by
  obtain ⟨A,B,s,t,u,κ,v,b,uw,uk,sc,lc,vw,first,same⟩ := col
  obtain ⟨D,ds⟩ := seed_exists Z S d
  have eq : La_d A=La_d D := funext fun a=>propext (relative_degree_factor Z real xr s deg ds a)
  obtain ⟨u',κ',_,eqκ,uw',uk',sc',lc'⟩ := move_native_strong_column (La_d A) (La_d D)
    (relativeModel Z A).nonempty (relativeModel Z D).nonempty
    (la_model_zf_l A Z s.transitive) (la_model_zf_l D Z ds.transitive) eq uw uk sc lc
  exact ⟨D,B,ds,t,u',κ',v,b,uw',uk',sc',lc',vw,first,eqκ.trans same⟩

include Z in
theorem vp_actual_hartogs_delta_bound {w R θ o S P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x) :
    ∃ D U B F V X Q L δ,
      RelDegreeSpace R S D ∧ RelMartin R S D U ∧ VpCutGraph Z S D B F ∧
      RelSectionSet D F V X ∧ RelQuotient U X Q ∧
      (∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r) ∧
      M.IsSetCodedWellOrder J L Q ∧ M.IsWellOrderType J L Q δ ∧ M.mem δ θ := by
  obtain ⟨G,sub,pos,col⟩ := strong_columns_positive Z real ad dc empty sord pord no
  exact vp_relative_hartogs_delta_bound Z real ad dc theta pord sub pos
    (fun x xG d deg=>strong_column_degree_factor Z real (sub x xG) deg (col x xG))

include Z in
theorem actual_second_cardinal_delta_exact {w R θ o S P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x) :
    ∃ D U B F V X Q L δ,
      RelDegreeSpace R S D ∧ RelMartin R S D U ∧ RelativeSecondGraph Z S D B F ∧
      (∀ d a v,Rd_entry_d d a F → M.mem v a → M.mem v V) ∧
      (∃ z,∀ d a,Rd_entry_d d a F → M.mem z a) ∧
      RelSectionSet D F V X ∧ RelQuotient U X Q ∧
      (∀ q r,Rd_entry_d q r L ↔ M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r) ∧
      M.IsSetCodedWellOrder J L Q ∧ M.IsWellOrderType J L Q δ ∧ M.mem δ θ := by
  obtain ⟨G,sub,pos,col⟩ := strong_columns_positive Z real ad dc empty sord pord no
  exact relative_second_cardinal_delta_exact Z real ad dc theta pord sub pos
    (fun x xG=>strong_column_limit Z (col x xG))

#print axioms strong_column_degree_factor
#print axioms vp_actual_hartogs_delta_bound
#print axioms actual_second_cardinal_delta_exact
end UltimateL.RouteCol
