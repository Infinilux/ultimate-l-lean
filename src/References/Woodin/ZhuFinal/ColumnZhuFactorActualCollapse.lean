import ColumnZhuFixedOrdinalFactor
import ColumnActualFactorCollapse
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Native bounded factor product collapse with the ordinal representative
bound supplied by the actual cone-quotient theorem. -/
theorem zhu_positive_factor_actual_collapse (e : FullMap M E) {w R S D b C U V η F X P L o : M.Domain}
    {H : E.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
    (data:ZhuDegreeData Z R D b C) (ul:Maximal_d (ℳ:=M) D U) (cc:Cc_d w D U)
    (cone:ZhuConeMeasure (M:=M) D C U)
    (ord : ∀ a,M.mem a S → M.IsOrdinal a) (lev : V_d J η V) (neη : ∃ a,M.mem a η)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ ZhuPositive (M:=M) b D C p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (hsub : E.MemberSubset H (e.map P))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x,M.mem x R → ∃ Y,Rd_entry_d x Y F ∧ M.mem o Y)
    (ne : ∃ f,M.mem f X) :
    ∃ Q C T B h,PositiveFactorQuotient ZE e (e.map X) H Q C T ∧ Wc_iso_d C T B h := by
  have body:=zhu_positive_body_law Z data pc order gen
  have all f (fx : M.mem f X) := ((secs f).mp fx).1
  obtain ⟨Q,C,T,quo⟩ := zhu_positive_factor_quotient Z ZE e real body order hsub gen all ne
  obtain ⟨P',K',pw,kf,kr⟩ := factor_rank_sections Z lev all
  obtain ⟨_,δ,_,_,_,L',_,_,_,_,_,_,_,oγ,lf,_,_,_,read⟩ :=
    zhu_actual_ordinal_factor Z ZE e real.1 dc data ul cc cone pc order hsub gen
      pw (v_ordinal_l J lev) neη
  let γ:=e.map δ
  have ordQ : PositiveOrdinalRank ZE e (e.map P') H L' γ :=
    ⟨oγ,lf,fun f g a b fa gb=>(read f g a b fa gb).1,fun f g a b fa gb=>(read f g a b fa gb).2⟩
  obtain ⟨k,kfn,dec⟩ := factor_quotient_rank Z ZE e quo ordQ kf kr all
    (fun p ph=>((pc p).mp (gen.proper p ph).1).1)
  have ext := zhu_positive_factor_extensional Z ZE e real ord body order gen secs car trans ffam quo
  obtain ⟨B,h,wc⟩ := actual_factor_collapse ZE oγ kfn dec ext
  exact ⟨Q,C,T,B,h,quo,wc⟩
#print axioms zhu_positive_factor_actual_collapse
end UltimateL.RouteCol
