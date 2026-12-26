import UBStrongCodeExternalRaw
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 2400000

theorem vp_image_bijection {f a C : N.Domain} (ff : N.IsSetBijectionFromTo I f a C) :
    M.IsSetBijectionFromTo J (e.map f) (e.map a) (e.map C) := by
  have fn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ff.1.1
  refine ⟨⟨fn,?_⟩,?_⟩
  · intro p q r pr qr
    obtain ⟨p',r',pr',ep,er⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full pr
    obtain ⟨q',r'',qr',eqQ,eqR⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full qr
    have same := e.inj (er.trans eqR.symm)
    subst r''
    exact ep.symm.trans ((congrArg e.map (ff.1.2 p' q' r' pr' qr')).trans eqQ)
  · intro y yC
    obtain ⟨y',y'C,ey⟩ := (e.full C y).mp yC
    obtain ⟨x,xa,xy⟩ := ff.2 y' y'C
    exact ⟨e.map x,e.mem.mpr xa,ey ▸
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 x y' f).mp xy⟩

include Z W in
theorem vp_image_index_maps {a b C L z F T f g l z' E U : N.Domain}
    (maps : VpIndexMaps a b C L z F T f g l z' E U) :
    VpIndexMaps (e.map a) (e.map b) (e.map C) (e.map L) (e.map z) (e.map F) (e.map T)
      (e.map f) (e.map g) (e.map l) (e.map z') (e.map E) (e.map U) := by
  have ent x y A := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 x y A
  have readL i j : Rd_entry_d i j (e.map l) ↔ ∃ p q,
      Rd_entry_d i p (e.map f) ∧ Rd_entry_d j q (e.map f) ∧ Rd_entry_d p q (e.map L) := by
    constructor
    · intro ij
      obtain ⟨i',j',ij',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ij
      obtain ⟨p,q,ip,jq,pq⟩ := (maps.2.1 i' j').mp ij'
      exact ⟨e.map p,e.map q,(ent i' p f).mp ip,(ent j' q f).mp jq,(ent p q L).mp pq⟩
    · rintro ⟨p,q,ip,jq,pq⟩
      obtain ⟨i',p',ip',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ip
      obtain ⟨j',q',jq',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full jq
      exact (ent i' j' l).mp ((maps.2.1 i' j').mpr ⟨p',q',ip',jq',(ent p' q' L).mpr pq⟩)
  have readE i j : Rd_entry_d i j (e.map E) ↔ ∃ D p,
      Rd_entry_d i D (e.map g) ∧ Rd_entry_d j p (e.map f) ∧ M.mem p D := by
    constructor
    · intro ij
      obtain ⟨i',j',ij',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ij
      obtain ⟨D,p,iD,jp,pD⟩ := (maps.2.2.1 i' j').mp ij'
      exact ⟨e.map D,e.map p,(ent i' D g).mp iD,(ent j' p f).mp jp,e.mem.mpr pD⟩
    · rintro ⟨D,p,iD,jp,pD⟩
      obtain ⟨i',D',iD',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full iD
      obtain ⟨j',p',jp',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full jp
      exact (ent i' j' E).mp ((maps.2.2.1 i' j').mpr ⟨D',p',iD',jp',e.mem.mp pD⟩)
  have readU i k : Rd_entry_d i k (e.map U) ↔ ∃ p,
      Rd_entry_d i p (e.map f) ∧ Rd_entry_d p k (e.map T) := by
    constructor
    · intro ik
      obtain ⟨i',k',ik',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ik
      obtain ⟨p,ip,pk⟩ := (maps.2.2.2.1 i' k').mp ik'
      exact ⟨e.map p,(ent i' p f).mp ip,(ent p k' T).mp pk⟩
    · rintro ⟨p,ip,pk⟩
      obtain ⟨i',p',ip',rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ip
      obtain ⟨p'',k',pk',eqP,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full pk
      have eq := e.inj eqP
      subst p''
      exact (ent i' k' U).mp ((maps.2.2.2.1 i' k').mpr ⟨p',ip',pk'⟩)
  have typed A (h : ∀ r,N.mem r A → ∃ i j,KPair_d N r i j) :
      ∀ r,M.mem r (e.map A) → ∃ i j,KPair_d M r i j := by
    intro r ra
    obtain ⟨r',ra',rfl⟩ := (e.full A r).mp ra
    obtain ⟨i,j,pair⟩ := h r' ra'
    exact ⟨e.map i,e.map j,image_kpair_l e.map e.full pair⟩
  exact ⟨(ent z' z f).mp maps.1,readL,readE,readU,typed l maps.2.2.2.2.1,
    typed E maps.2.2.2.2.2.1,typed U maps.2.2.2.2.2.2⟩

include Z in
theorem vp_external_index_sound {S A w R a b l z E U : N.Domain} {y : M.Domain}
    (allOrd : ∀ α,M.IsOrdinal α → ∃ a,N.IsOrdinal a ∧ e.map a=α)
    (real : Baire_d I w R) (sub : N.MemberSubset A R) (od : Ob_d S A)
    (non : ∃ v,N.mem v A) (ss : ∀ α,N.mem α S → N.IsOrdinal α)
    (code : VpCanonicalCode W S A w a b l z E U)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,N.mem y R → (N.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env N 2) (vpPay_m φ)))
    (out : VpIndexOutput (e.map a) (e.map b) (e.map l) (e.map z) (e.map E) (e.map U) y) :
    Formula.satisfies (⟨fun i=>[e.map S,y].get i,fun _=>e.map S⟩ : Env M 2) (vpPay_m φ) := by
  obtain ⟨C,L,z',F,T,q,r,f,g,raw,ce,fe,maps⟩ := code
  obtain ⟨H,filter,hits,output⟩ := (vp_index_output_equiv Z (vp_image_bijection Z W e ce.1.2.1)
    (vp_image_bijection Z W e fe.1.2.1) (vp_image_index_maps Z W e maps)).mp out
  exact vp_external_raw_sound Z W e allOrd real sub od non ss raw φ closed pay filter hits output

#print axioms vp_image_index_maps
#print axioms vp_external_index_sound
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
