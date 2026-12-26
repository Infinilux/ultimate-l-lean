import ColumnVpPrikryStack
import YesMetaZFC.SetTheory.Card.CantorBernstein
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure TwoTrackCode (w Q B : M.Domain) : Prop where
  prod : M.IsCartesianProduct J Q w w
  bij : M.IsSetBijectionFromTo J B Q w
set_predicate TrackDigit / trackDigit_m (B a b m) in M :=
  ⟪∃q,kpair0_sat_l(q,a,b)∧rd_entry0_sat_l(q,m,B)⟫

theorem two_track_code_exists {w : M.Domain} (hw : M.IsOmega w) :
    ∃Q B,TwoTrackCode Z w Q B := by
  obtain ⟨Q,pQ⟩ := ZF.exists_cartesianProduct Z J w w
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtainₛ (point) A,af,ar := ⟪i∈w ↦ q∈Q | kpair0_sat_l(q,i,o)⟫ using J
  case value =>
    intro i iw
    obtain ⟨q,qi⟩ := J.total i o
    exact ⟨q,(pQ q).mpr ⟨i,iw,o,ow,qi⟩,qi,fun v hv=>kpair_unique_l M Z.1 qi hv⟩
  have ainj : M.IsSetInjectionFromTo J A w Q :=
    ⟨af,fun i j q iq jq=>(kpair_injective_l M ((ar i q).mp iq).2 ((ar j q).mp jq).2).1⟩
  have wc : M.CardinalLessOrEqual J w w := ZF.exists_inclusionInjection Z J (fun _ h=>h)
  obtain ⟨B,bij⟩ := ZF.equinumerous_of_cardinalLessOrEqual Z J (ZF.countable_product_l J Z hw wc wc pQ) ⟨A,ainj⟩
  exact ⟨Q,B,pQ,bij⟩

include Z in
theorem track_digit_encode {w Q B a b : M.Domain} (code : TwoTrackCode Z w Q B)
    (aw : M.mem a w) (bw : M.mem b w) : ∃ m,M.mem m w∧TrackDigit (M:=M) B a b m := by
  obtain ⟨q,qa⟩ := J.total a b
  obtain ⟨m,mw,qm⟩ := code.bij.1.1.2.2 q ((code.prod q).mpr ⟨a,aw,b,bw,qa⟩)
  exact ⟨m,mw,q,qa,qm⟩

include Z in
theorem track_digit_decode {w Q B m : M.Domain} (code : TwoTrackCode Z w Q B)
    (mw : M.mem m w) : ∃a b,M.mem a w∧M.mem b w∧TrackDigit (M:=M) B a b m := by
  obtain ⟨q,qQ,qm⟩ := code.bij.2 m mw
  obtain ⟨a,aw,b,bw,qa⟩ := (code.prod q).mp qQ
  exact ⟨a,b,aw,bw,q,qa,qm⟩

include Z in
theorem track_digit_unique {w Q B a b m n : M.Domain} (code : TwoTrackCode Z w Q B)
    (one : TrackDigit (M:=M) B a b m) (two : TrackDigit (M:=M) B a b n) : m=n := by
  obtain ⟨q,qa,qm⟩ := one
  obtain ⟨r,ra,rn⟩ := two
  obtain rfl := kpair_unique_l M Z.1 qa ra
  exact code.bij.1.1.1.2 q m n qm rn

include Z in
theorem track_digit_injective {w Q B a b c d m : M.Domain} (code : TwoTrackCode Z w Q B)
    (one : TrackDigit (M:=M) B a b m) (two : TrackDigit (M:=M) B c d m) : a=c∧b=d := by
  obtain ⟨q,qa,qm⟩ := one
  obtain ⟨r,ra,rm⟩ := two
  obtain rfl := code.bij.1.2 q r m qm rm
  exact kpair_injective_l M qa ra

include Z in
theorem track_digit_bounds {w Q B a b m : M.Domain} (code : TwoTrackCode Z w Q B)
    (hit : TrackDigit (M:=M) B a b m) : M.mem a w∧M.mem b w∧M.mem m w := by
  obtain ⟨q,qa,qm⟩ := hit
  obtain ⟨c,cw,d,dw,qcd⟩ := (code.prod q).mp (code.bij.1.1.input_mem_of_pairMember qm)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qa qcd
  exact ⟨cw,dw,code.bij.1.1.output_mem_of_pairMember qm⟩

#print axioms two_track_code_exists
end UltimateL.RouteCol
