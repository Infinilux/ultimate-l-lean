import ColumnMathiasRankStages
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure RankedULarge (F X U E B Q H r : M.Domain) : Prop where
  ordinal : M.IsOrdinal H
  sub : M.MemberSubset Q F
  includesBad : ∀ t,M.mem t F → M.mem t B → M.mem t Q
  rank : M.IsSetFunctionFromTo J r Q H
  inside : ∀ t,M.mem t Q → ¬ M.mem t B →
    ∃ A,M.mem A U ∧ ∀ q s,M.mem q A → M.mem s F → ChoiceNext E t q s →
      M.mem s Q ∧ ∀ i j,Rd_entry_d t i r → Rd_entry_d s j r → M.mem j i
  outside : ∀ t,M.mem t F → ¬ M.mem t Q →
    ∃ A,M.mem A U ∧ ∀ q s,M.mem q A → M.mem s F → ChoiceNext E t q s → ¬ M.mem s Q

include Z in
theorem large_attractor_fixed_rank {F X U E B : M.Domain}
    (ult : Maximal_d (ℳ:=M) X U)
    (unique : ∀ t q s z,ChoiceNext E t q s → ChoiceNext E t q z → s=z) :
    ∃ Q H r,RankedULarge Z F X U E B Q H r := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z F
  obtain ⟨H,hH⟩ := ZF.exists_hartogsNumber Z J P
  have oH := hH.1
  obtain ⟨P',G,pow',fn,law⟩ := large_attractor_stages Z (F:=F) (X:=X) (U:=U) (E:=E) (B:=B) oH
  have pp : P'=P := Z.1.eq_of_same_members P' P fun x=>(pow' x).trans (pow x).symm
  subst P'
  have notinj : ¬ M.IsSetInjectionFromTo J G H P := fun inj=>KP.mem_irrefl_d K H ((hH.2 H oH).mpr ⟨G,inj⟩)
  obtain ⟨a,b,Q,aq,bq,ne⟩ : ∃ a b Q,Rd_entry_d a Q G ∧ Rd_entry_d b Q G ∧ a≠b := by
    apply Classical.byContradiction
    intro no
    exact notinj ⟨fn,fun a b Q aq bq=>Classical.byContradiction fun ne=>no ⟨a,b,Q,aq,bq,ne⟩⟩
  have aH := fn.input_mem_of_pairMember aq
  have bH := fn.input_mem_of_pairMember bq
  have same : ∃ a b,M.mem a b ∧ M.mem a H ∧ M.mem b H ∧ Rd_entry_d a Q G ∧ Rd_entry_d b Q G := by
    rcases KP.ordinal_trichotomy_l K (oH.mem aH) (oH.mem bH) with eq|ab|ba
    · exact (ne eq).elim
    · exact ⟨a,b,ab,aH,bH,aq,bq⟩
    · exact ⟨b,a,ba,bH,aH,bq,aq⟩
  obtain ⟨i,j,ij,iH,jH,iq,jq⟩ := same
  have qF := (pow Q).mp (fn.output_mem_of_pairMember iq)
  have add {a b C D : M.Domain} (ab : M.mem a b) (ac : Rd_entry_d a C G) (bd : Rd_entry_d b D G) :
      M.MemberSubset C D := fun x xc=>
    (law b D bd x).mpr ⟨(pow C).mp (fn.output_mem_of_pairMember ac) x xc,.inr (.inl ⟨a,ab,C,ac,xc⟩)⟩
  have take {a x : M.Domain} (ax : AttrAt (M:=M) G a x) (ai : M.mem a i ∨ a=i) : M.mem x Q := by
    obtain ⟨C,ac,xc⟩ := ax
    rcases ai with ai|rfl
    · exact add ai ac iq x xc
    · exact fn.1.2 a C Q ac iq ▸ xc
  have oldQ x (xQ : M.mem x Q) : AttrOld (M:=M) G j x := ⟨i,ij,Q,iq,xQ⟩
  have total x (xQ : M.mem x Q) : ∃ a,M.mem a H ∧ AttrFirst (M:=M) G a x := by
    obtainₛ D,cut := ⟪a ∈ H | AttrAt(G,a,x)⟫
    obtain ⟨a,ad,min⟩ := KP.mem_minimal_exists_d K ⟨i,(cut i).mpr ⟨iH,Q,iq,xQ⟩⟩
    obtain ⟨ah,at'⟩ := (cut a).mp ad
    exact ⟨a,ah,at',fun ⟨b,ba,c,bc,xc⟩=>min b ((cut b).mpr ⟨oH.transitive a ah b ba,c,bc,xc⟩) ba⟩
  have uniq {x} a b (aH : M.mem a H) (bH : M.mem b H) (fa : AttrFirst (M:=M) G a x) (fb : AttrFirst (M:=M) G b x) : a=b := by
    rcases KP.ordinal_trichotomy_l K (oH.mem aH) (oH.mem bH) with eq|ab|ba
    · exact eq
    · obtain ⟨c,ac,xc⟩ := fa.1
      exact (fb.2 ⟨a,ab,c,ac,xc⟩).elim
    · obtain ⟨c,bc,xc⟩ := fb.1
      exact (fa.2 ⟨b,ba,c,bc,xc⟩).elim
  obtainₛ r,rf,read := ⟪x ∈ Q ↦ a ∈ H | a ∈ H ∧ AttrFirst(G,a,x)⟫ using J
  case unique =>
    intro x _ a b ha hb
    exact uniq a b ha.1 hb.1 ha.2 hb.2
  have first x a (xa : Rd_entry_d x a r) := ((read x a).mp xa).2.2
  have low x a (xa : Rd_entry_d x a r) : M.mem a i ∨ a=i := by
    rcases KP.ordinal_trichotomy_l K (oH.mem (rf.output_mem_of_pairMember xa)) (oH.mem iH) with eq|lt|gt
    · exact .inr eq
    · exact .inl lt
    · exact ((first x a xa).2 ⟨i,gt,Q,iq,rf.input_mem_of_pairMember xa⟩).elim
  have earlier {x y a : M.Domain} (xa : Rd_entry_d x a r) (old : AttrOld (M:=M) G a y) :
      M.mem y Q ∧ ∀ b,Rd_entry_d y b r → M.mem b a := by
    obtain ⟨c,ca,C,cC,yC⟩ := old
    have cH := fn.input_mem_of_pairMember cC
    have ci : M.mem c i := (low x a xa).elim (fun ai=>(oH.mem iH).transitive a ai c ca) (fun eq=>eq ▸ ca)
    have yQ := take ⟨C,cC,yC⟩ (.inl ci)
    refine ⟨yQ,fun b yb=>?_⟩
    rcases KP.ordinal_trichotomy_l K (oH.mem (rf.output_mem_of_pairMember yb)) (oH.mem cH) with eq|lt|gt
    · exact eq.symm ▸ ca
    · exact (oH.mem (rf.output_mem_of_pairMember xa)).transitive c ca b lt
    · exact ((first y b yb).2 ⟨c,gt,C,cC,yC⟩).elim
  refine ⟨Q,H,r,⟨oH,qF,fun x xf xb=>(law i Q iq x).mpr ⟨xf,.inl xb⟩,rf,?_,?_⟩⟩
  · intro t tq nB
    obtain ⟨a,_,ta⟩ := rf.2.2 t tq
    obtain ⟨C,ac,tc⟩ := (first t a ta).1
    obtain ⟨A,au,ar⟩ := (((law a C ac t).mp tc).2.resolve_left nB).resolve_left (first t a ta).2
    refine ⟨A,au,?_⟩
    intro q s qa sf next
    obtain ⟨_,z,zf,n',zo⟩ := (ar q).mp qa
    obtain rfl := unique t q s z next n'
    obtain ⟨sq,lr⟩ := earlier ta zo
    exact ⟨sq,fun b c tb sc=>(rf.1.2 t a b ta tb) ▸ lr c sc⟩
  · intro t tf nt
    obtainₛ A,ar := ⟪q ∈ X | ∃ s ∈ Q,ChoiceNext(E,t,q,s)⟫
    obtainₛ C,cr := ⟪q ∈ X | ¬ ∃ s ∈ Q,ChoiceNext(E,t,q,s)⟫
    obtainₛ Y,pY := ⟪𝒫(X)⟫
    rcases maximal_decides_d K pY ult (fun q qa=>((ar q).mp qa).1)
      (fun q=>(cr q).trans (and_congr_right fun qx=>not_congr ((ar q).trans (and_iff_right qx)).symm)) with au|cu
    · obtainₛ V,vr := ⟪q ∈ X | ∃ s ∈ F,ChoiceNext(E,t,q,s) ∧ AttrOld(G,j,s)⟫
      have vu := ult.1.2.2.1 A V au (fun q qa=>by
        obtain ⟨qx,s,sQ,n⟩ := (ar q).mp qa
        exact (vr q).mpr ⟨qx,s,qF s sQ,n,oldQ s sQ⟩) (fun q qv=>((vr q).mp qv).1)
      exact (nt ((law j Q jq t).mpr ⟨tf,.inr (.inr ⟨V,vu,vr⟩)⟩)).elim
    · exact ⟨C,cu,fun q s cq sf n sQ=>((cr q).mp cq).2 ⟨s,sQ,n⟩⟩
#print axioms large_attractor_fixed_rank
end UltimateL.RouteCol
