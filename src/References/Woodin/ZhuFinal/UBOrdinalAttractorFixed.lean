import UBOrdinalAttractor
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate AttrAt / attrAt_m (G a x) in M using Z.1 :=
  ⟪∃ V, rd_entry0_sat_l(a,V,G) ∧ x ∈ V⟫

set_predicate AttrFirst / attrFirst_m (G a x) in M using Z.1 :=
  ⟪AttrAt(G,a,x) ∧ ¬ AttrOld(G,a,x)⟫

structure RankedAttractor (F E B U Q H r : M.Domain) : Prop where
  ordinal : M.IsOrdinal H
  sub : M.MemberSubset Q F
  includesBad : ∀ x, M.mem x F → M.mem x B → M.mem x Q
  rank : M.IsSetFunctionFromTo I r Q H
  openInside : ∀ x, M.mem x Q → ¬ M.mem x B → M.mem x U →
    ∃ y, M.mem y Q ∧ Rd_entry_d x y E ∧
      ∀ i j, Rd_entry_d x i r → Rd_entry_d y j r → M.mem j i
  closedInside : ∀ x, M.mem x Q → ¬ M.mem x B → ¬ M.mem x U →
    ∀ y, M.mem y F → Rd_entry_d x y E →
      M.mem y Q ∧ ∀ i j, Rd_entry_d x i r → Rd_entry_d y j r → M.mem j i
  openOutside : ∀ x, M.mem x F → ¬ M.mem x Q → M.mem x U →
    ∀ y, M.mem y F → Rd_entry_d x y E → ¬ M.mem y Q
  closedOutside : ∀ x, M.mem x F → ¬ M.mem x Q → ¬ M.mem x U →
    ∃ y, M.mem y F ∧ Rd_entry_d x y E ∧ ¬ M.mem y Q

include Z in
theorem attractor_fixed_rank {F E B U : M.Domain} :
    ∃ Q H r, RankedAttractor Z F E B U Q H r := by
  classical
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z F
  obtain ⟨H,hH⟩ := ZF.exists_hartogsNumber Z I P
  have oH := hH.1
  obtain ⟨P',G,pow',fn,law⟩ := attractor_stages Z (F:=F) (E:=E) (B:=B) (U:=U) oH
  have pp : P'=P := Z.1.eq_of_same_members P' P fun x=>(pow' x).trans (pow x).symm
  subst P'
  have notinj : ¬ M.IsSetInjectionFromTo I G H P := fun inj=>KP.mem_irrefl_d K H ((hH.2 H oH).mpr ⟨G,inj⟩)
  obtain ⟨a,b,Q,aq,bq,ne⟩ : ∃ a b Q, Rd_entry_d a Q G ∧ Rd_entry_d b Q G ∧ a≠b := by
    apply Classical.byContradiction
    intro no
    exact notinj ⟨fn,fun a b Q aq bq=>Classical.byContradiction fun ne=>no ⟨a,b,Q,aq,bq,ne⟩⟩
  have aH := fn.input_mem_of_pairMember aq
  have bH := fn.input_mem_of_pairMember bq
  have same : ∃ a b, M.mem a b ∧ M.mem a H ∧ M.mem b H ∧ Rd_entry_d a Q G ∧ Rd_entry_d b Q G := by
    rcases KP.ordinal_trichotomy_l K (oH.mem aH) (oH.mem bH) with eq|ab|ba
    · exact (ne eq).elim
    · exact ⟨a,b,ab,aH,bH,aq,bq⟩
    · exact ⟨b,a,ba,bH,aH,bq,aq⟩
  obtain ⟨i,j,ij,iH,jH,iq,jq⟩ := same
  have qF := (pow Q).mp (fn.output_mem_of_pairMember iq)
  have add {a b C D : M.Domain} (ab : M.mem a b) (ac : Rd_entry_d a C G) (bd : Rd_entry_d b D G) :
      M.MemberSubset C D := fun x xc=>
    (law b D bd x).mpr ⟨(pow C).mp (fn.output_mem_of_pairMember ac) x xc,.inr (.inl ⟨a,ab,C,ac,xc⟩)⟩
  have take {a x : M.Domain} (aH : M.mem a H) (ax : AttrAt (M:=M) G a x) (ai : M.mem a i ∨ a=i) :
      M.mem x Q := by
    obtain ⟨C,ac,xc⟩ := ax
    rcases ai with ai|rfl
    · exact add ai ac iq x xc
    · exact fn.1.2 a C Q ac iq ▸ xc
  have oldQ x (xQ : M.mem x Q) : AttrOld (M:=M) G j x := ⟨i,ij,Q,iq,xQ⟩
  have total x (xQ : M.mem x Q) : ∃ a, M.mem a H ∧ AttrFirst (M:=M) G a x := by
    obtainₛ D,cut := ⟪a ∈ H | AttrAt(G,a,x)⟫
    obtain ⟨a,ad,min⟩ := KP.mem_minimal_exists_d K ⟨i,(cut i).mpr ⟨iH,Q,iq,xQ⟩⟩
    obtain ⟨ah,at'⟩ := (cut a).mp ad
    exact ⟨a,ah,at',fun ⟨b,ba,c,bc,xc⟩=>min b ((cut b).mpr ⟨oH.transitive a ah b ba,c,bc,xc⟩) ba⟩
  have unique {x} a b (aH : M.mem a H) (bH : M.mem b H) (fa : AttrFirst (M:=M) G a x) (fb : AttrFirst (M:=M) G b x) : a=b := by
    rcases KP.ordinal_trichotomy_l K (oH.mem aH) (oH.mem bH) with eq|ab|ba
    · exact eq
    · obtain ⟨c,ac,xc⟩ := fa.1
      exact (fb.2 ⟨a,ab,c,ac,xc⟩).elim
    · obtain ⟨c,bc,xc⟩ := fb.1
      exact (fa.2 ⟨b,ba,c,bc,xc⟩).elim
  obtainₛ r,rf,read := ⟪x ∈ Q ↦ a ∈ H | a ∈ H ∧ AttrFirst(G,a,x)⟫ using I
  case unique =>
    intro x _ a b ha hb
    exact unique a b ha.1 hb.1 ha.2 hb.2
  have first x a (xa : Rd_entry_d x a r) := ((read x a).mp xa).2.2
  have low x a (xa : Rd_entry_d x a r) : M.mem a i ∨ a=i := by
    rcases KP.ordinal_trichotomy_l K (oH.mem (rf.output_mem_of_pairMember xa)) (oH.mem iH) with eq|lt|gt
    · exact .inr eq
    · exact .inl lt
    · exact ((first x a xa).2 ⟨i,gt,Q,iq,rf.input_mem_of_pairMember xa⟩).elim
  have earlier {x y a : M.Domain} (xa : Rd_entry_d x a r) (old : AttrOld (M:=M) G a y) :
      M.mem y Q ∧ ∀ b, Rd_entry_d y b r → M.mem b a := by
    obtain ⟨c,ca,C,cC,yC⟩ := old
    have cH := fn.input_mem_of_pairMember cC
    have ci : M.mem c i := (low x a xa).elim (fun ai=>(oH.mem iH).transitive a ai c ca) (fun eq=>eq ▸ ca)
    have yQ := take cH ⟨C,cC,yC⟩ (.inl ci)
    refine ⟨yQ,fun b yb=>?_⟩
    rcases KP.ordinal_trichotomy_l K (oH.mem (rf.output_mem_of_pairMember yb)) (oH.mem cH) with eq|lt|gt
    · exact eq.symm ▸ ca
    · exact (oH.mem (rf.output_mem_of_pairMember xa)).transitive c ca b lt
    · exact ((first y b yb).2 ⟨c,gt,C,cC,yC⟩).elim
  have trigger x a (xa : Rd_entry_d x a r) (noB : ¬ M.mem x B) :
      (M.mem x U ∧ ∃ y, M.mem y F ∧ Rd_entry_d x y E ∧ AttrOld (M:=M) G a y) ∨
      (¬ M.mem x U ∧ ∀ y, M.mem y F → Rd_entry_d x y E → AttrOld (M:=M) G a y) := by
    obtain ⟨C,ac,xc⟩ := (first x a xa).1
    have h := ((law a C ac x).mp xc).2
    exact h.resolve_left noB |>.resolve_left (first x a xa).2
  refine ⟨Q,H,r,⟨oH,qF,fun x xf xb=>(law i Q iq x).mpr ⟨xf,.inl xb⟩,rf,?_,?_,?_,?_⟩⟩
  · intro x xQ nb xu
    obtain ⟨a,_,xa⟩ := rf.2.2 x xQ
    obtain ⟨_,y,yF,xy,yo⟩ := (trigger x a xa nb).resolve_right (fun h=>h.1 xu)
    obtain ⟨yQ,rank⟩ := earlier xa yo
    exact ⟨y,yQ,xy,fun b c xb yc=>(rf.1.2 x a b xa xb) ▸ rank c yc⟩
  · intro x xQ nb xu y yF xy
    obtain ⟨a,_,xa⟩ := rf.2.2 x xQ
    obtain ⟨_,h⟩ := (trigger x a xa nb).resolve_left (fun h=>xu h.1)
    obtain ⟨yQ,rank⟩ := earlier xa (h y yF xy)
    exact ⟨yQ,fun b c xb yc=>(rf.1.2 x a b xa xb) ▸ rank c yc⟩
  · intro x xf nq xu y yf xy yQ
    exact nq ((law j Q jq x).mpr ⟨xf,.inr (.inr (.inl ⟨xu,y,yf,xy,oldQ y yQ⟩))⟩)
  · intro x xf nq xu
    apply Classical.byContradiction
    intro no
    exact nq ((law j Q jq x).mpr ⟨xf,.inr (.inr (.inr ⟨xu,fun y yf xy=>oldQ y
      (Classical.byContradiction fun yn=>no ⟨y,yf,xy,yn⟩)⟩))⟩)
#print axioms attractor_fixed_rank
end UltimateL.HODSeat.UBScaleSource
