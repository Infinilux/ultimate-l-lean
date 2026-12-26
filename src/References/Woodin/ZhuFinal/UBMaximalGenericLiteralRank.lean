import UBMaximalInvariantOnto
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 2500000

/-- Larson's ordinal representative lemma in the actual generic
extension: one internal function ranks all old ordinal functions
modulo the positive generic. The ranks are ordinals of the extension,
and both equality and strict order are exact on the entire source. -/
theorem vp_positive_generic_literal_rank (e : FullMap M E)
    {w R S P L F γ : M.Domain} {H : E.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (hsub : E.MemberSubset H (e.map P))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (space : M.IsFunctionSpace J F R γ) (ord : M.IsOrdinal γ)
    (ne : ∃ o,M.mem o γ) :
    ∃ I δ k Q,M.IsOrdinal δ ∧
      (∀ f,M.mem f I ↔ M.mem f F ∧ VpInvariant (M:=M) S f) ∧
      M.IsSetFunctionFromTo J k I δ ∧ M.IsSetSurjectiveOnto J k I δ ∧
      (∀ f g a b,Rd_entry_d f a k → Rd_entry_d g b k →
        (a=b ↔ VpInvEq (M:=M) R S f g) ∧ (M.mem a b ↔ VpInvLt (M:=M) R S f g)) ∧
      E.IsOrdinal (e.map δ) ∧ E.IsSetFunctionFromTo JE Q (e.map F) (e.map δ) ∧
      E.IsSetSurjectiveOnto JE Q (e.map F) (e.map δ) ∧
      (∀ f a,Rd_entry_d f a k → Rd_entry_d (e.map f) (e.map a) Q) ∧
      ∀ f g a b,Rd_entry_d (e.map f) a Q → Rd_entry_d (e.map g) b Q →
        (a=b ↔ ∃ p,E.mem (e.map p) H ∧ GroundEqOn f g p) ∧
        (E.mem a b ↔ ∃ p,E.mem (e.map p) H ∧ GroundMemOn f g p) := by
  obtain ⟨I,δ,k,od,inv,kf,konto,kread⟩ := vp_invariant_rank_onto Z real ad dc space ord ne
  obtain ⟨o,og⟩ := ne
  obtain ⟨f0,ff0,_⟩ := fn0_constant_l K (A:=R) og
  obtain ⟨P0,C,T,quo⟩ := positive_factor_quotient Z ZE e real pc order hsub gen
    (fun f ff=>fn0_of_function_l K ((space f).mp ff)) ⟨f0,(space f0).mpr (fn0_function_l K ff0)⟩
  have ent (x y f : M.Domain) : Rd_entry_d x y f ↔ Rd_entry_d (e.map x) (e.map y) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 x y f
  let F' := e.map F
  let I' := e.map I
  let δ' := e.map δ
  let k' := e.map k
  have eod : E.IsOrdinal δ' := image_ordinal_l e.map e.inj e.full Z.1
    (fun _ => KP.mem_minimal_exists_d KE) od
  have ekf := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full kf
  have ei {f : M.Domain} (fi : M.mem f I) : M.IsSetFunctionFromTo J f R γ ∧ VpInvariant (M:=M) S f :=
    ⟨(space f).mp ((inv f).mp fi).1,((inv f).mp fi).2⟩
  have transfer {h h' : M.Domain} (hi : M.mem h I) (hi' : M.mem h' I)
      {a b : E.Domain} (ha : Rd_entry_d (e.map h) a k') (hb : Rd_entry_d (e.map h') b k') :
      (a=b ↔ ∃ p,E.mem (e.map p) H ∧ GroundEqOn h h' p) ∧
      (E.mem a b ↔ ∃ p,E.mem (e.map p) H ∧ GroundMemOn h h' p) := by
    obtain ⟨u,uδ,rfl⟩ := (e.full δ a).mp (ekf.output_mem_of_pairMember ha)
    obtain ⟨v,vδ,rfl⟩ := (e.full δ b).mp (ekf.output_mem_of_pairMember hb)
    have comp := kread h h' u v ((ent h u k).mpr ha) ((ent h' v k).mpr hb)
    have gc := vp_generic_invariant_compare Z real ad pc order gen (ei hi).1 (ei hi').1 (ei hi).2 (ei hi').2
    exact ⟨(show e.map u=e.map v ↔ u=v from ⟨fun h=>e.inj h,congrArg e.map⟩).trans (comp.1.trans gc.1),
      e.mem.trans (comp.2.trans gc.2)⟩
  obtainₛ (point) Q,qf,read := ⟪f ∈ F' ↦ a ∈ δ' | ∃ h ∈ I',∃ c,
    rd_entry0_sat_l(f,c,P0) ∧ rd_entry0_sat_l(h,c,P0) ∧ rd_entry0_sat_l(h,a,k')⟫ using JE
  case value =>
    intro f ff
    obtain ⟨fOld,fOldMem,ef⟩ := (e.full F _).mp ff
    subst f
    obtain ⟨h,hi,p,pg,eq⟩ := vp_generic_invariant_rep Z (w:=w) pc order gen space inv ord ⟨o,og⟩ fOldMem
    obtain ⟨c,cC,fc⟩ := quo.proj.2.2 (e.map fOld) (e.mem.mpr fOldMem)
    obtain ⟨d,dC,hd⟩ := quo.proj.2.2 (e.map h) (e.mem.mpr ((inv h).mp hi).1)
    have cd := (quo.eq_read fOld h c d fc hd).mpr ⟨p,pg,eq⟩
    subst d
    obtain ⟨a,aδ,ha⟩ := kf.2.2 h hi
    refine ⟨e.map a,e.mem.mpr aδ,⟨e.map h,e.mem.mpr hi,c,fc,hd,(ent h a k).mp ha⟩,?_⟩
    rintro b ⟨h',hi',c',fc',hc',hb⟩
    obtain ⟨hOld,hOldMem,eh⟩ := (e.full I _).mp hi'
    subst h'
    have cc := quo.proj.1.2 _ c' c fc' fc
    subst c'
    exact (transfer hi hOldMem ((ent h a k).mp ha) hb).1.mpr
      ((quo.eq_read h hOld c c hd hc').mp rfl)
  have literal f a (fa : Rd_entry_d f a k) : Rd_entry_d (e.map f) (e.map a) Q := by
    have fi := kf.input_mem_of_pairMember fa
    have ff := ((inv f).mp fi).1
    obtain ⟨c,cC,fc⟩ := quo.proj.2.2 (e.map f) (e.mem.mpr ff)
    exact (read _ _).mpr ⟨e.mem.mpr ff,e.map f,e.mem.mpr fi,c,fc,fc,(ent f a k).mp fa⟩
  have onto : E.IsSetSurjectiveOnto JE Q F' δ' := by
    intro a aδ
    obtain ⟨a0,a0δ,ea⟩ := (e.full δ a).mp aδ
    subst a
    obtain ⟨f,fi,fa⟩ := konto a0 a0δ
    exact ⟨e.map f,e.mem.mpr ((inv f).mp fi).1,literal f a0 fa⟩
  refine ⟨I,δ,k,Q,od,inv,kf,konto,kread,eod,qf,onto,literal,?_⟩
  intro f g a b fa gb
  obtain ⟨_,h,hi,c,fc,hc,ha⟩ := (read (e.map f) a).mp fa
  obtain ⟨_,h',hi',d,gd,hd,hb⟩ := (read (e.map g) b).mp gb
  obtain ⟨hOld,hOldMem,eh⟩ := (e.full I _).mp hi
  subst h
  obtain ⟨kOld,kOldMem,ek⟩ := (e.full I _).mp hi'
  subst h'
  have cmp := transfer hOldMem kOldMem ha hb
  exact ⟨cmp.1.trans ((quo.eq_read hOld kOld c d hc hd).symm.trans (quo.eq_read f g c d fc gd)),
    cmp.2.trans ((quo.mem_read hOld kOld c d hc hd).symm.trans (quo.mem_read f g c d fc gd))⟩
#print axioms vp_positive_generic_literal_rank
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
