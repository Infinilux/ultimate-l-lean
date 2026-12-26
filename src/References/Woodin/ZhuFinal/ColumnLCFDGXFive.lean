import ColumnLCFDSourceFiniteTuple
import ColumnLCFDSourceGXIntersection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)
theorem source_gx_five {c X1 X2 X3 X4 X5:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ)
    (l1:StrongStageLarge Z src c X1) (l2:StrongStageLarge Z src c X2)
    (l3:StrongStageLarge Z src c X3) (l4:StrongStageLarge Z src c X4) (l5:StrongStageLarge Z src c X5):
    ∃i,(hb_model_l Z q).mem i src.T.len∧(hb_model_l Z q).mem i X1∧(hb_model_l Z q).mem i X2∧
      (hb_model_l Z q).mem i X3∧(hb_model_l Z q).mem i X4∧(hb_model_l Z q).mem i X5:=by
  obtain ⟨P12,r12⟩:=KP.exists_pair (ZF.modelsKP W) X1 X2
  obtain ⟨P34,r34⟩:=KP.exists_pair (ZF.modelsKP W) X3 X4
  obtain ⟨P4,r4⟩:=KP.exists_unionOfTwo (ZF.modelsKP W) P12 P34
  obtain ⟨P5,r5⟩:=KP.exists_singleton (ZF.modelsKP W) X5
  obtain ⟨P,rP⟩:=KP.exists_unionOfTwo (ZF.modelsKP W) P4 P5
  have pRead x:(hb_model_l Z q).mem x P↔x=X1∨x=X2∨x=X3∨x=X4∨x=X5:=by
    rw [rP,r4,r12,r34,r5]
    exact ⟨fun h=>h.elim (fun h=>h.elim (fun h=>h.elim Or.inl (fun h=>.inr (.inl h)))
      (fun h=>.inr (.inr (h.imp id Or.inl)))) (fun h=>.inr (.inr (.inr (.inr h)))),
      fun h=>h.elim (fun h=>.inl (.inl (.inl h))) (fun h=>h.elim (fun h=>.inl (.inl (.inr h)))
        (fun h=>h.elim (fun h=>.inl (.inr (.inl h))) (fun h=>h.elim (fun h=>.inl (.inr (.inr h))) Or.inr)))⟩
  have f0:(hb_model_l Z q).IsSetFunctionFromTo I0 src.z src.z P:=
    fn0_function_l (ZF.modelsKP W) ⟨fun x hx=>(src.ze x hx).elim,fun x hx=>(src.ze x hx).elim,fun x hx=>(src.ze x hx).elim⟩
  obtain ⟨n1,F1,n1w,f1,e1⟩:=ZF.fseq_end_exists_l I0 W src.real.1 src.zw f0 ((pRead X1).mpr (.inl rfl))
  obtain ⟨n2,F2,n2w,f2,e2⟩:=ZF.fseq_end_exists_l I0 W src.real.1 n1w f1 ((pRead X2).mpr (.inr (.inl rfl)))
  obtain ⟨n3,F3,n3w,f3,e3⟩:=ZF.fseq_end_exists_l I0 W src.real.1 n2w f2 ((pRead X3).mpr (.inr (.inr (.inl rfl))))
  obtain ⟨n4,F4,n4w,f4,e4⟩:=ZF.fseq_end_exists_l I0 W src.real.1 n3w f3 ((pRead X4).mpr (.inr (.inr (.inr (.inl rfl)))))
  obtain ⟨n5,F5,n5w,f5,e5⟩:=ZF.fseq_end_exists_l I0 W src.real.1 n4w f4 ((pRead X5).mpr (.inr (.inr (.inr (.inr rfl)))))
  obtain ⟨Y,yr,sub⟩:=full_tuple_exists C src.real.1 n5w (fn0_of_function_l (ZF.modelsKP W) f5) ((pRead X5).mpr (.inr (.inr (.inr (.inr rfl)))))
  have carry {A B i v:(hb_model_l Z q).Domain} (s:(hb_model_l Z q).MemberSubset A B) (iv:Rd_entry_d i v A):Rd_entry_d i v B:=by
    obtain ⟨p,pair,pa⟩:=iv;exact ⟨p,pair,s p pa⟩
  have last1:Rd_entry_d src.z X1 F1:=(Fseq_end_d.entries_l I0 W.1 e1 f0.2.1 ..).mpr (.inr ⟨rfl,rfl⟩)
  have last2:Rd_entry_d n1 X2 F2:=(Fseq_end_d.entries_l I0 W.1 e2 f1.2.1 ..).mpr (.inr ⟨rfl,rfl⟩)
  have last3:Rd_entry_d n2 X3 F3:=(Fseq_end_d.entries_l I0 W.1 e3 f2.2.1 ..).mpr (.inr ⟨rfl,rfl⟩)
  have last4:Rd_entry_d n3 X4 F4:=(Fseq_end_d.entries_l I0 W.1 e4 f3.2.1 ..).mpr (.inr ⟨rfl,rfl⟩)
  have last5:Rd_entry_d n4 X5 F5:=(Fseq_end_d.entries_l I0 W.1 e5 f4.2.1 ..).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨i,ii,all⟩:=source_gx_counted_intersection Z src ct yr.1.1
    (fun i iw=>by obtain ⟨v,_,iv⟩:=yr.1.2.2 i iw;exact ⟨v,iv⟩)
    (fun i v iw iv=>by rcases (pRead v).mp (yr.1.output_mem_of_pairMember iv) with rfl|rfl|rfl|rfl|rfl
                       exact l1;exact l2;exact l3;exact l4;exact l5)
  exact ⟨i,ii,all src.z X1 src.zw (carry sub (carry (Fseq_end_d.subset_l I0 e5) (carry (Fseq_end_d.subset_l I0 e4)
      (carry (Fseq_end_d.subset_l I0 e3) (carry (Fseq_end_d.subset_l I0 e2) last1))))),
    all n1 X2 n1w (carry sub (carry (Fseq_end_d.subset_l I0 e5) (carry (Fseq_end_d.subset_l I0 e4)
      (carry (Fseq_end_d.subset_l I0 e3) last2)))),
    all n2 X3 n2w (carry sub (carry (Fseq_end_d.subset_l I0 e5) (carry (Fseq_end_d.subset_l I0 e4) last3))),
    all n3 X4 n3w (carry sub (carry (Fseq_end_d.subset_l I0 e5) last4)),all n4 X5 n4w (carry sub last5)⟩
end
#print axioms source_gx_five
end UltimateL.RouteCol.LCFD
