import UBDerivedLevyProductFullMap
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

set_predicate VpLevyIndex / vp_levy_index_m (T i ξ) in W :=
  ⟪∃ D B L b F R Γ,VpLevyDecode(T,i,D,B,L,b,F,R,Γ)∧ξ∈D⟫

include CW in
theorem vp_levy_partition {ω A A₀ T U : W.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (ord:∀ i κ,Entry_d W i κ A→W.IsOrdinal κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t) :
    ∃ lam,W.IsOrdinal lam∧
      (∀ ξ,W.mem ξ lam↔∃ i κ,W.mem i ω∧Entry_d W i κ A∧W.mem ξ κ)∧
      (∀ ξ,W.mem ξ lam↔∃ i,W.mem i ω∧VpLevyIndex T i ξ)∧
      ∀ ξ i j,W.mem i ω→W.mem j ω→VpLevyIndex T i ξ→VpLevyIndex T j ξ→i=j := by
  obtain ⟨V,vr⟩ := ZF.exists_range_of_setFunction Z J af.1 af.2.1
  obtain ⟨lam,un⟩ := KP.exists_union K V
  have vo κ (κV:W.mem κ V) : W.IsOrdinal κ := by
    obtain ⟨i,ik⟩ := (vr κ).mp κV
    exact ord i κ ik
  have lo := Structure.IsOrdinal.of_union K un vo
  have literal ξ : W.mem ξ lam↔∃ i κ,W.mem i ω∧Entry_d W i κ A∧W.mem ξ κ := by
    constructor
    · intro h
      obtain ⟨κ,κV,ξκ⟩ := (un ξ).mp h
      obtain ⟨i,ik⟩ := (vr κ).mp κV
      exact ⟨i,κ,af.input_mem_of_pairMember ik,ik,ξκ⟩
    · rintro ⟨i,κ,iw,ik,ξκ⟩
      exact (un ξ).mpr ⟨κ,(vr κ).mpr ⟨i,ik⟩,ξκ⟩
  refine ⟨lam,lo,literal,?_,?_⟩
  · intro ξ
    constructor
    · intro xiLam
      obtain ⟨i,κ,iw,ik,ξκ⟩ := (literal ξ).mp xiLam
      let ρ : Env W 2 := ⟨fun i=>[A,ξ].get i,fun _=>ξ⟩
      let φ : UnarySchema 2 := {code:=closedₛ .existsE (.conj
          (entry_m (.bound 1) .newest (.bound 2)) (.disj (.mem (.bound 3) .newest)
            (Formula.extensionalEq (.bound 3) .newest)))}
      have sat j : φ.denote ρ j↔∃ δ,Entry_d W j δ A∧(W.mem ξ δ∨ξ=δ) := by
        simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
          entry_sat_l W Z.1,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,
          Formula.satisfies_extensionalEq_iff_eq Z.1]
        rfl
      obtain ⟨E,er⟩ := ZF.separation_exists_d Z φ ρ ω
      have ne : ∃ j,W.mem j E := ⟨i,(er i).mpr ⟨iw,(sat i).mpr ⟨κ,ik,.inl ξκ⟩⟩⟩
      obtain ⟨j,jE,least⟩ := (hw.isOrdinal K).wellOrder.least E (fun a aE=>((er a).mp aE).1) ne
      have jw := ((er j).mp jE).1
      obtain ⟨δ,jδ,ξδ⟩ := (sat j).mp ((er j).mp jE).2
      obtain ⟨δ',D,B,L,b,F,R,Γ,jδ',dec,hD,block,bB,top,O,fs,order,OF,map⟩ :=
        vp_levy_decode_at CW tf rows jw
      obtain rfl := af.1.2 j δ δ' jδ jδ'
      have pred (k:W.Domain) (kj:W.mem k j) (γ:W.Domain) (kγ:Entry_d W k γ A) : W.mem γ ξ := by
        have kw := (hw.isOrdinal K).transitive j jw k kj
        have notE : ¬W.mem k E := by
          intro kE
          rcases least k kE with same|jk
          · exact KP.mem_irrefl_d K j ((Z.1.eq_of_same_members j k same).symm ▸ kj)
          · exact KP.mem_irrefl_d K j (((hw.isOrdinal K).mem jw).transitive k kj j jk)
        have ng : ¬(W.mem ξ γ∨ξ=γ) := fun h=>notE ((er k).mpr ⟨kw,(sat k).mpr ⟨γ,kγ,h⟩⟩)
        have xo := lo.mem xiLam
        rcases KP.ordinal_trichotomy_l K (ord k γ kγ) xo with eq|lt|gt
        · exact (ng (.inr eq.symm)).elim
        · exact lt
        · exact (ng (.inl gt)).elim
      exact ⟨j,jw,D,B,L,b,F,R,Γ,dec,(hD ξ).mpr ⟨ξδ,pred⟩⟩
    · rintro ⟨i,iw,D,B,L,b,F,R,Γ,dec,ξD⟩
      obtain ⟨κ,D',B',L',b',F',R',Γ',ik,dec',hD,block,bB,top,O,fs,order,OF,map⟩ :=
        vp_levy_decode_at CW tf rows iw
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
      obtain ⟨j,suc,jw⟩ := hw.1.2 i iw
      obtain ⟨δ,δA,jδ⟩ := af.2.2 j jw
      have κδ := inc i j κ δ suc.predecessor_mem ik jδ
      exact (literal ξ).mpr ⟨j,δ,jw,jδ,((hD ξ).mp ξD).1.elim
        ((ord j δ jδ).transitive κ κδ ξ) (fun eq=>eq ▸ κδ)⟩
  · intro ξ i j iw jw hi hj
    obtain ⟨D,B,L,b,F,R,Γ,dec,ξD⟩ := hi
    obtain ⟨D',B',L',b',F',R',Γ',dec',ξD'⟩ := hj
    obtain ⟨κ,D₁,B₁,L₁,b₁,F₁,R₁,Γ₁,ik,di,id,bl,bb,bt,oo,ff,oo',ff',mm⟩ :=
      vp_levy_decode_at CW tf rows iw
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec di
    obtain ⟨δ,D₂,B₂,L₂,b₂,F₂,R₂,Γ₂,jδ,dj,jd,bl',bb',bt',oo'',ff'',oo''',ff''',mm'⟩ :=
      vp_levy_decode_at CW tf rows jw
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec' dj
    have contra {a b:W.Domain} (ao:W.IsOrdinal a) (ba:W.mem a b) (le:W.mem b a∨b=a) : False := by
      rcases le with h|rfl
      · exact KP.mem_irrefl_d K a (ao.transitive b h a ba)
      · exact KP.mem_irrefl_d K _ ba
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem jw) with eq|lt|gt
    · exact eq
    · exact (contra (ord i κ ik) (((jd ξ).mp ξD').2 i lt κ ik) ((id ξ).mp ξD).1).elim
    · exact (contra (ord j δ jδ) (((id ξ).mp ξD).2 j gt δ jδ) ((jd ξ).mp ξD').1).elim

#print axioms vp_levy_partition
end UltimateL.HODSeat.RelativeDegree.Vopenka
