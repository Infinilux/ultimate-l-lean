import ColumnVpClosingFunction
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- An actual progressing ordinal clock has a proper countable supremum
at every start below the uncountable regular top. No external sequence
or external well-foundedness is used. -/
theorem vp_progressing_sup {w θ H a : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I θ) (wθ : M.mem w θ)
    (hf : M.IsSetFunctionFromTo I H θ θ)
    (prog : ∀α β,Rd_entry_d α β H→M.mem α β) (aθ : M.mem a θ) :
    ∃G γ,M.IsSetFunctionFromTo I G w θ∧M.mem γ θ∧M.IsOrdinal γ∧M.mem a γ∧
      (∀i j α β,M.SuccessorOf j i→Rd_entry_d i α G→Rd_entry_d j β G→Rd_entry_d α β H)∧
      (∀i β,Rd_entry_d i β G→M.mem β γ)∧
      (∀b,M.mem b γ↔∃i β,Rd_entry_d i β G∧M.mem b β)∧
      (∀b,M.mem b γ→∃c,M.mem c γ∧M.mem b c) := by
  obtain ⟨G,gf,gzero,gstep⟩ := ZFC.iterate_l I Z hw hf aθ
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  have gR : M.IsSetFunctionFromTo I G w R := ⟨gf.1,gf.2.1,fun i iw=>by
    obtain ⟨b,bθ,ib⟩ := gf.2.2 i iw
    exact ⟨b,(rr b).mpr ⟨i,ib⟩,ib⟩⟩
  have gs : M.IsSetSurjectiveOnto I G w R := fun b br=>by
    obtain ⟨i,ib⟩ := (rr b).mp br
    exact ⟨i,gf.input_mem_of_pairMember ib,ib⟩
  obtain ⟨F,ff⟩ := ZF.exists_identityBijection Z I w
  have Rc := ZF.ordinal_image_bound_l I Z (hw.isOrdinal K) ⟨F,ff.1⟩ gR gs
  have Rθ : M.MemberSubset R θ := fun b br=>by
    obtain ⟨i,ib⟩ := (rr b).mp br
    exact gf.output_mem_of_pairMember ib
  obtain ⟨c,cθ,bound⟩ := (ZF.small_subset_bounded_l I Z reg Rθ wθ Rc).exists_bound
  obtain ⟨γ,gr⟩ := KP.exists_union K R
  have gr' b : M.mem b γ↔∃i β,Rd_entry_d i β G∧M.mem b β := by
    constructor
    · intro bγ
      obtain ⟨β,βR,bβ⟩ := (gr b).mp bγ
      obtain ⟨i,iβ⟩ := (rr β).mp βR
      exact ⟨i,β,iβ,bβ⟩
    · rintro ⟨i,β,iβ,bβ⟩
      exact (gr b).mpr ⟨β,(rr β).mpr ⟨i,iβ⟩,bβ⟩
  have gt : M.TransitiveSet γ := by
    intro x xγ y yx
    obtain ⟨i,b,ib,xb⟩ := (gr' x).mp xγ
    exact (gr' y).mpr ⟨i,b,ib,(reg.isCardinal.1.mem (gf.output_mem_of_pairMember ib)).transitive x xb y yx⟩
  have gsub : M.MemberSubset γ c := by
    intro b bγ
    obtain ⟨i,β,iβ,bβ⟩ := (gr' b).mp bγ
    rcases bound β ((rr β).mpr ⟨i,iβ⟩) with eq|bc
    · exact eq ▸ bβ
    · exact (reg.isCardinal.1.mem cθ).transitive β bc b bβ
  have go := (reg.isCardinal.1.mem cθ).of_transitive_subset gsub gt
  have gθ : M.mem γ θ := (ordinal_subset_cases_l K go (reg.isCardinal.1.mem cθ) gsub).elim
    (fun h=>h.symm ▸ cθ) (fun h=>reg.isCardinal.1.transitive c cθ γ h)
  have inside i b (ib : Rd_entry_d i b G) : M.mem b γ := by
    obtain ⟨j,s,jw⟩ := hw.1.2 i (gf.input_mem_of_pairMember ib)
    obtain ⟨β,βθ,jβ⟩ := gf.2.2 j jw
    exact (gr' b).mpr ⟨j,β,jβ,prog b β (gstep i j b β s ib jβ)⟩
  obtain ⟨z,ze,zw⟩ := hw.1.1
  exact ⟨G,γ,gf,gθ,go,inside z a (gzero z ze),gstep,inside,gr',fun b bγ=>by
    obtain ⟨i,β,iβ,bβ⟩ := (gr' b).mp bγ
    exact ⟨β,inside i β iβ,bβ⟩⟩

/-- Actual proper cut closed under an arbitrary fixed finitary rule
table. The cutoff carrier is the exact full union of earlier stages. -/
theorem vp_growing_closed_cut {B P θ F D w κ S T Q K' a : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (reg : M.IsRegularCardinal I θ) (κθ : M.mem κ θ) (wθ : M.mem w θ)
    (limit : ∀a,M.mem a θ→∃b,M.mem b θ∧M.mem a b)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (stages : ∀a X,Rd_entry_d a X F→M.CardinalLessOrEqual I X κ)
    (space : Fseq_space_d I w D S) (prod : M.IsCartesianProduct I Q T S)
    (kf : M.IsSetFunctionFromTo I K' Q D) (tc : M.CardinalLessOrEqual I T κ)
    (aθ : M.mem a θ) :
    ∃γ X,M.mem γ θ∧M.IsOrdinal γ∧M.mem a γ∧
      M.TransitiveSet X∧M.MemberSubset X D∧Fc_closed_d I w T K' X∧
      (∀x,M.mem x X↔∃b Y,M.mem b γ∧Rd_entry_d b Y F∧M.mem x Y) := by
  obtain ⟨H,hf,hr⟩ := vp_closing_function Z rec read reg κθ limit hw inf stages space prod kf tc
  obtain ⟨G,γ,gf,gθ,go,ag,step,inside,cofinal,lim⟩ := vp_progressing_sup Z hw reg wθ hf
    (fun a b ab=>(hr a b ab).1) aθ
  obtain ⟨V,vr⟩ := ZF.exists_range_of_setFunction Z I rec.1.2.1 rec.1.2.2
  have fV : M.IsSetFunctionFromTo I F θ V := ⟨rec.1.2.1,rec.1.2.2,fun b bθ=>by
    obtain ⟨Y,bY⟩ := (rec.1.2.2 b).mp bθ
    exact ⟨Y,(vr Y).mpr ⟨b,bY⟩,bY⟩⟩
  obtain ⟨L,lf,lr⟩ := ZF.exists_compositionFunction Z I gf fV
  have lread i Y (iY : Rd_entry_d i Y L) : ∃b,Rd_entry_d i b G∧Rd_entry_d b Y F := ((lr i Y).mp iY).2
  have lstep i j X Y (s : M.SuccessorOf j i) (iX : Rd_entry_d i X L) (jY : Rd_entry_d j Y L) :
      ∃C,Fc_step_d I w T K' X C∧M.MemberSubset C Y := by
    obtain ⟨b,ib,bX⟩ := lread i X iX
    obtain ⟨c,jc,cY⟩ := lread j Y jY
    obtain ⟨bc,X',Y',C,bX',cY',st,cy⟩ := hr b c (step i j b c s ib jc)
    have eqX := rec.1.2.1.2 b X X' bX bX'
    have eqY := rec.1.2.1.2 c Y Y' cY cY'
    exact ⟨C,eqX.symm ▸ st,eqY.symm ▸ cy⟩
  have mono := ZF.cc_increasing_of_successor_l I Z hw lf (fun i j X Y s iX jY x xx=>by
    obtain ⟨C,st,cy⟩ := lstep i j X Y s iX jY
    exact cy x ((st x).mpr (.inl xx)))
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I lf.1 lf.2.1
  obtain ⟨X,xr⟩ := KP.exists_union K R
  have hu : Cc_union_d I L X := fun x=>(xr x).trans ⟨fun ⟨Y,YR,xy⟩=>by
    obtain ⟨i,iY⟩ := (rr Y).mp YR
    exact ⟨i,Y,iY,xy⟩,fun ⟨i,Y,iY,xy⟩=>⟨Y,(rr Y).mpr ⟨i,iY⟩,xy⟩⟩
  have cut x : M.mem x X↔∃b Y,M.mem b γ∧Rd_entry_d b Y F∧M.mem x Y := by
    constructor
    · intro xX
      obtain ⟨i,Y,iY,xy⟩ := (hu x).mp xX
      obtain ⟨b,ib,bY⟩ := lread i Y iY
      exact ⟨b,Y,inside i b ib,bY,xy⟩
    · rintro ⟨b,Y,bγ,bY,xy⟩
      obtain ⟨i,c,ic,bc⟩ := (cofinal b).mp bγ
      obtain ⟨U,cU⟩ := (rec.1.2.2 c).mp (gf.output_mem_of_pairMember ic)
      have iU := (lr i U).mpr ⟨gf.input_mem_of_pairMember ic,c,ic,cU⟩
      exact (hu x).mpr ⟨i,U,iU,(vp_grow_chart_mono Z rec bY cU bc).2 x xy⟩
  have tr : M.TransitiveSet X := by
    intro x xx y yx
    obtain ⟨b,Y,bγ,bY,xy⟩ := (cut x).mp xx
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,yt,_,_⟩ := vp_grow_chart_stage Z rec bY
    exact (cut y).mpr ⟨b,Y,bγ,bY,yt x xy y yx⟩
  refine ⟨γ,X,gθ,go,ag,tr,fun x xx=>by
    obtain ⟨b,Y,bγ,bY,xy⟩ := (cut x).mp xx
    exact (read x).mpr ⟨b,Y,bY,xy⟩,?_,cut⟩
  rintro x ⟨n,s,t,p,hn,hs,ht,hp,hx⟩
  obtain ⟨i,Y,iY,sy⟩ := ZF.cc_fseq_bound_l I Z hw lf mono hu hn hs
  obtain ⟨j,ij,jw⟩ := hw.1.2 i (lf.input_mem_of_pairMember iY)
  obtain ⟨U,_,jU⟩ := lf.2.2 j jw
  obtain ⟨C,st,cu⟩ := lstep i j Y U ij iY jU
  exact (hu x).mpr ⟨j,U,jU,cu x ((st x).mpr (.inr ⟨n,s,t,p,hn,sy,ht,hp,hx⟩))⟩

#print axioms vp_growing_closed_cut
end UltimateL.RouteCol

