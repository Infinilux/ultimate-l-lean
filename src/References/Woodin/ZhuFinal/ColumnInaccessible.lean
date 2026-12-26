import ColumnOrdinalGraphTransfer
import UBRelativeSecondTransfer
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.Model.Forcing.Ground.Regularity
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M V W : Structure.{0}} (Z : M.Models ZF) (S : V.Models ZF) (T : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP S)
local_alias "L" => kp_pair_l (ZF.modelsKP T)

include Z T in
theorem native_injection_reflect (h : FullMap W M) {F X Y : W.Domain}
    (inj : M.IsSetInjectionFromTo J (h.map F) (h.map X) (h.map Y)) :
    W.IsSetInjectionFromTo L F X Y := by
  have pairdown t (ht : W.mem t F) : ∃ a b,KPair_d W t a b := by
    obtain ⟨a,b,p⟩ := inj.1.1.1 (h.map t) (h.mem.mpr ht)
    obtain ⟨a',ha,ea⟩ := (h.full X a).mp (inj.1.input_mem_of_pairMember ⟨h.map t,p,h.mem.mpr ht⟩)
    obtain ⟨b',hb,eb⟩ := (h.full Y b).mp (inj.1.output_mem_of_pairMember ⟨h.map t,p,h.mem.mpr ht⟩)
    obtain ⟨q,qp⟩ := L.total a' b'
    have eq : h.map q=h.map t := kpair_unique_l M Z.1 (image_kpair_l h.map h.full qp) (ea.symm ▸ eb.symm ▸ p)
    exact ⟨a',b',h.inj eq ▸ qp⟩
  have ent (a b : W.Domain) : Rd_entry_d a b F ↔ Rd_entry_d (h.map a) (h.map b) (h.map F) :=
    image_entry_iff_l h.map h.inj h.full (KP.exists_pair (ZF.modelsKP T)) Z.1 a b F
  refine ⟨⟨⟨pairdown,?_⟩,?_,?_⟩,?_⟩
  · intro a b c ab ac
    exact h.inj (inj.1.1.2 _ _ _ ((ent a b).mp ab) ((ent a c).mp ac))
  · intro a
    constructor
    · intro ha
      obtain ⟨b,bb⟩ := (inj.1.2.1 (h.map a)).mp (h.mem.mpr ha)
      obtain ⟨b',_,rfl⟩ := (h.full Y b).mp (inj.1.output_mem_of_pairMember bb)
      exact ⟨b',(ent a b').mpr bb⟩
    · rintro ⟨b,ab⟩
      exact h.mem.mp (inj.1.input_mem_of_pairMember ((ent a b).mp ab))
  · intro a ha
    obtain ⟨b,bY,ab⟩ := inj.1.2.2 (h.map a) (h.mem.mpr ha)
    obtain ⟨b',hb,rfl⟩ := (h.full Y b).mp bY
    exact ⟨b',hb,(ent a b').mpr ab⟩
  · intro a b c ac bc
    exact h.inj (inj.2 _ _ _ ((ent a c).mp ac) ((ent b c).mp bc))


include T in
theorem no_injection_first_omega {v b : W.Domain} (_hw : W.IsOmega v)
    (first : W.IsCardinalSuccessor L b v) : ¬ W.CardinalLessOrEqual L b v := by
  intro inj
  exact first.1.2 v first.2.1 (ZF.equinumerous_of_cardinalLessOrEqual T L
    (ZF.exists_inclusionInjection T L (first.1.1.transitive v first.2.1)) inj)

include T in
theorem below_first_omega_countable {v b α : W.Domain} (hw : W.IsOmega v)
    (first : W.IsCardinalSuccessor L b v) (ab : W.mem α b) :
    W.CardinalLessOrEqual L α v := by
  obtain ⟨c,hart⟩ := ZF.exists_hartogsNumber T L v
  have vc := (hart.2 v (hw.isOrdinal (ZF.modelsKP T))).mpr (ZF.exists_inclusionInjection T L (fun _ a => a))
  have ac : W.mem α c := (first.2.2 c (hart.isCardinal T L) vc).elim
    (fun eq=>eq ▸ ab) (fun bc=>hart.1.transitive b bc α ab)
  exact (hart.2 α (first.1.1.mem ab)).mp ac

include Z S T in
theorem cardinal_transfers_down_countable {w : M.Domain} {κ : V.Domain} {v b : W.Domain}
    (e : FullMap V M) (h : FullMap W M)
    (hw : M.IsOmega w) (hv : W.IsOmega v) (first : W.IsCardinalSuccessor L b v)
    (same : e.map κ=h.map b) (ct : M.CardinalLessOrEqual J (e.map κ) w)
    (transfer : ∀ c : V.Domain,∀ η : M.Domain,M.IsOrdinal η → M.CardinalLessOrEqual J η w →
      M.MemberSubset (e.map c) η → ∃ d : W.Domain,h.map d=e.map c) :
    V.IsCardinal I κ := by
  have oκ := (KP.kp_ord_image_l (ZF.modelsKP S) K e.map e.inj e.full).mpr
    (same.symm ▸ (KP.kp_ord_image_l (ZF.modelsKP T) K h.map h.inj h.full).mp first.1.1)
  refine ⟨oκ,fun α aκ eq=>?_⟩
  obtain ⟨F,Fi⟩ := eq.symm S I
  have sub t (tF : V.mem t F) : ∃ a b,V.mem a κ ∧ V.mem b κ ∧ KPair_d V t a b := by
    obtain ⟨a,b,p⟩ := Fi.1.1.1.1 t tF
    have aa := Fi.1.1.input_mem_of_pairMember ⟨t,p,tF⟩
    have bt := Fi.1.1.output_mem_of_pairMember ⟨t,p,tF⟩
    exact ⟨a,b,aa,oκ.transitive α aκ b bt,p⟩
  obtain ⟨A,ea⟩ := countable_ordinal_relation_reflect Z S T e h hw oκ first.1.1 same ct sub transfer
  obtain ⟨a,ab,eqα⟩ := (h.full b (e.map α)).mp (same ▸ e.mem.mpr aκ)
  have native := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full Fi.1
  have inj' : M.IsSetInjectionFromTo J (h.map A) (h.map b) (h.map a) := by
    rw [ea,←same,eqα]; exact native
  have funj := native_injection_reflect Z T h inj'
  obtain ⟨g,gj⟩ := below_first_omega_countable T hv first ab
  obtain ⟨k,kj⟩ := ZF.exists_compositionInjection T L funj gj
  exact no_injection_first_omega T hv first ⟨k,kj⟩


include Z S T in
theorem reflected_power_family_not_large {w : M.Domain} {κ α P : V.Domain} {v b C : W.Domain}
    (e : FullMap V M) (h : FullMap W M)
    (hw : M.IsOmega w) (hv : W.IsOmega v) (first : W.IsCardinalSuccessor L b v)
    (same : e.map κ=h.map b) (ct : M.CardinalLessOrEqual J (e.map κ) w)
    (aκ : V.mem α κ) (power : V.IsPowerSetOf P α)
    (cover : ∀ p,V.mem p P → M.mem (e.map p) (h.map C))
    (count : W.CardinalLessOrEqual L C v)
    (transfer : ∀ c : V.Domain,∀ η : M.Domain,M.IsOrdinal η → M.CardinalLessOrEqual J η w →
      M.MemberSubset (e.map c) η → ∃ d : W.Domain,h.map d=e.map c) :
    ¬ V.CardinalLessOrEqual I κ P := by
  rintro ⟨F,inj⟩
  have oκ := (KP.kp_ord_image_l (ZF.modelsKP S) K e.map e.inj e.full).mpr
    (same.symm ▸ (KP.kp_ord_image_l (ZF.modelsKP T) K h.map h.inj h.full).mp first.1.1)
  obtain ⟨Q,prod⟩ := ZF.exists_cartesianProduct S I κ α
  obtainₛ E,er := ⟪t ∈ Q | ∃ i ∈ κ,∃ j ∈ α,∃ p ∈ P,
    kpair0_sat_l(t,i,j) ∧ rd_entry0_sat_l(i,p,F) ∧ j ∈ p⟫
  have sub t (tE : V.mem t E) : ∃ a b,V.mem a κ ∧ V.mem b κ ∧ KPair_d V t a b := by
    obtain ⟨_,i,ik,j,ja,p,pp,ij,ip,jp⟩ := (er t).mp tE
    exact ⟨i,j,ik,oκ.transitive α aκ j ja,ij⟩
  obtain ⟨E',eE⟩ := countable_ordinal_relation_reflect Z S T e h hw oκ first.1.1 same ct sub transfer
  obtain ⟨a,_ab,ea⟩ := (h.full b (e.map α)).mp (same ▸ e.mem.mpr aκ)
  have routeV (i j p : V.Domain) (ik : V.mem i κ) (ja : V.mem j α)
      (pp : V.mem p P) (ip : Rd_entry_d i p F) :
      Rd_entry_d i j E ↔ V.mem j p := by
    constructor
    · rintro ⟨t,pair,tE⟩
      obtain ⟨_,i',ik',j',ja',p',pp',pair',ip',jp'⟩ := (er t).mp tE
      obtain ⟨rfl,rfl⟩ := kpair_injective_l V pair pair'
      exact (inj.1.1.2 i p' p ip' ip) ▸ jp'
    · intro jp
      obtain ⟨t,pair⟩ := I.total i j
      exact ⟨t,pair,(er t).mpr ⟨(prod t).mpr ⟨i,ik,j,ja,pair⟩,i,ik,j,ja,p,pp,pair,ip,jp⟩⟩
  have readV (i j : V.Domain) :
      Rd_entry_d i j E ↔ Rd_entry_d (e.map i) (e.map j) (e.map E) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP S)) Z.1 i j E
  have readW (i j : W.Domain) :
      Rd_entry_d i j E' ↔ Rd_entry_d (h.map i) (h.map j) (h.map E') :=
    image_entry_iff_l h.map h.inj h.full (KP.exists_pair (ZF.modelsKP T)) Z.1 i j E'
  have src (u : W.Domain) (ub : W.mem u b) :
      ∃ i p d,V.mem i κ ∧ V.mem p P ∧ Rd_entry_d i p F ∧
        W.mem d C ∧ e.map i=h.map u ∧ e.map p=h.map d := by
    obtain ⟨i,ik,ei⟩ := (e.full κ (h.map u)).mp (same.symm ▸ h.mem.mpr ub)
    obtain ⟨p,pp,ip⟩ := inj.1.2.2 i ik
    obtain ⟨d,dc,ed⟩ := (h.full C (e.map p)).mp (cover p pp)
    exact ⟨i,p,d,ik,pp,ip,dc,ei,ed.symm⟩
  have matchval {u d : W.Domain} {i p : V.Domain}
      (ik : V.mem i κ) (pp : V.mem p P) (ip : Rd_entry_d i p F)
      (ei : e.map i=h.map u) (ed : e.map p=h.map d) :
      (∀ z,W.mem z d → W.mem z a) ∧
      (∀ z,W.mem z a → (W.mem z d ↔ Rd_entry_d u z E')) := by
    refine ⟨?_,?_⟩
    · intro z zd
      have zp : M.mem (h.map z) (e.map p) := ed.symm ▸ h.mem.mpr zd
      obtain ⟨j,jp,ej⟩ := (e.full p (h.map z)).mp zp
      have ja := (power p).mp pp j jp
      exact h.mem.mp (ea ▸ ej ▸ e.mem.mpr ja)
    · intro z za
      obtain ⟨j,ja,ej⟩ := (e.full α (h.map z)).mp (ea.symm ▸ h.mem.mpr za)
      have left : W.mem z d ↔ V.mem j p :=
        h.mem.symm.trans (by rw [←ed,←ej]; exact e.mem)
      have right : Rd_entry_d u z E' ↔ Rd_entry_d i j E :=
        (readW u z).trans (by rw [←ei,←ej,eE]; exact (readV i j).symm)
      exact left.trans ((routeV i j p ik ja pp ip).symm.trans right.symm)
  obtainₛ (point) G,gf,gr := ⟪u ∈ b ↦ d ∈ C |
    (∀ z ∈ d,z ∈ a) ∧ (∀ z ∈ a, z ∈ d ↔ rd_entry0_sat_l(u,z,E'))⟫ using L
  case value =>
    intro u ub
    obtain ⟨i,p,d,ik,pp,ip,dc,ei,ed⟩ := src u ub
    obtain ⟨sub,rd⟩ := matchval ik pp ip ei ed
    refine ⟨d,dc,⟨sub,rd⟩,?_⟩
    intro z hZ
    symm
    apply T.1.eq_of_same_members z d
    intro y
    constructor
    · intro yz
      exact (rd y (hZ.1 y yz)).mpr ((hZ.2 y (hZ.1 y yz)).mp yz)
    · intro yd
      exact (hZ.2 y (sub y yd)).mpr ((rd y (sub y yd)).mp yd)
  have gi : W.IsSetInjectionFromTo L G b C := by
    refine ⟨gf,?_⟩
    intro u v d ud vd
    obtain ⟨i,p,d₁,ik,pp,ip,dc,ei,ed⟩ := src u (gf.input_mem_of_pairMember ud)
    obtain ⟨j,q,d₂,jk,qp,jq,dc',ej,ed'⟩ := src v (gf.input_mem_of_pairMember vd)
    have d1 : d₁=d := gf.1.2 u d₁ d
      ((gr u d₁).mpr ⟨gf.input_mem_of_pairMember ud,matchval ik pp ip ei ed⟩) ud
    have d2 : d₂=d := gf.1.2 v d₂ d
      ((gr v d₂).mpr ⟨gf.input_mem_of_pairMember vd,matchval jk qp jq ej ed'⟩) vd
    have pq : p=q := e.inj (ed.trans ((congrArg h.map d1).trans ((congrArg h.map d2).symm.trans ed'.symm)))
    exact h.inj (ei.symm.trans ((congrArg e.map (inj.2 i j p ip (pq.symm ▸ jq))).trans ej))
  obtain ⟨e',ej⟩ := count
  obtain ⟨k,kj⟩ := ZF.exists_compositionInjection T L gi ej
  exact no_injection_first_omega T hv first ⟨k,kj⟩


include Z T in
theorem relative_strong_limit_of_column_cover (AC : V.Models ZFC)
    {w : M.Domain} {κ : V.Domain} {v b : W.Domain}
    (e : FullMap V M) (h : FullMap W M)
    (hw : M.IsOmega w) (hv : W.IsOmega v) (first : W.IsCardinalSuccessor L b v)
    (same : e.map κ=h.map b) (ct : M.CardinalLessOrEqual J (e.map κ) w)
    (cover : ∀ α P,V.mem α κ → V.IsPowerSetOf P α →
      ∃ C : W.Domain,W.CardinalLessOrEqual L C v ∧
        ∀ p,V.mem p P → M.mem (e.map p) (h.map C))
    (transfer : ∀ c : V.Domain,∀ η : M.Domain,M.IsOrdinal η → M.CardinalLessOrEqual J η w →
      M.MemberSubset (e.map c) η → ∃ d : W.Domain,h.map d=e.map c) :
    V.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) κ ∧
      V.IsLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l AC))) κ := by
  let ZS := ZFC.models_zf_l AC
  let IS := kp_pair_l (ZF.modelsKP ZS)
  have card := cardinal_transfers_down_countable Z ZS T e h hw hv first same ct transfer
  have pw α P (aκ : V.mem α κ) (power : V.IsPowerSetOf P α) :
      ∃ μ,V.mem μ κ ∧ V.IsCardinal IS μ ∧ V.Equinumerous IS μ P := by
    obtain ⟨C,cc,cp⟩ := cover α P aκ power
    have notbig := reflected_power_family_not_large Z ZS T e h hw hv first same ct aκ power cp cc transfer
    obtain ⟨μ,mc,me⟩ := ZFC.cardinal_rep_l IS AC P
    have mκ : V.mem μ κ := by
      rcases Structure.IsOrdinal.trichotomy ZS.1 mc.1 card.1
        (KP.difference_exists_d (ZF.modelsKP ZS)) (KP.intersection_exists_d (ZF.modelsKP ZS) μ κ) with eq|lt|gt
      · have eq' := ZS.1.eq_of_same_members μ κ eq
        obtain ⟨f,fj⟩ := me
        exact (notbig ⟨f,eq' ▸ fj.1⟩).elim
      · exact lt
      · obtain ⟨f,fj⟩ := me
        obtain ⟨g,gj⟩ := ZF.exists_inclusionInjection ZS IS (mc.1.transitive κ gt)
        obtain ⟨k,kj⟩ := ZF.exists_compositionInjection ZS IS gj fj.1
        exact (notbig ⟨k,kj⟩).elim
    exact ⟨μ,mκ,mc,me⟩
  refine ⟨⟨card,?_⟩,⟨card,?_⟩⟩
  · intro α aκ P power
    obtain ⟨μ,mκ,mc,me⟩ := pw α P aκ power
    obtain ⟨f,fj⟩ := me.symm ZS IS
    obtain ⟨g,gj⟩ := ZF.exists_inclusionInjection ZS IS (card.1.transitive μ mκ)
    obtain ⟨k,kj⟩ := ZF.exists_compositionInjection ZS IS fj.1 gj
    refine ⟨⟨k,kj⟩,fun eq=>?_⟩
    exact card.2 μ mκ (me.trans ZS IS eq)
  · intro α aκ
    obtain ⟨P,power⟩ := ZF.exists_powerSet ZS α
    obtain ⟨μ,mκ,mc,me⟩ := pw α P aκ power
    have cant := ZF.cardinalLess_powerSet ZS IS power
    have aμ : V.mem α μ := by
      rcases Structure.IsOrdinal.trichotomy ZS.1 (card.1.mem aκ) mc.1
        (KP.difference_exists_d (ZF.modelsKP ZS)) (KP.intersection_exists_d (ZF.modelsKP ZS) α μ) with eq|lt|gt
      · exact (cant.2 ((ZS.1.eq_of_same_members α μ eq).symm ▸ me)).elim
      · exact lt
      · obtain ⟨f,fj⟩ := me.symm ZS IS
        obtain ⟨g,gj⟩ := ZF.exists_inclusionInjection ZS IS ((card.1.mem aκ).transitive μ gt)
        obtain ⟨k,kj⟩ := ZF.exists_compositionInjection ZS IS fj.1 gj
        exact (cant.2 (ZF.equinumerous_of_cardinalLessOrEqual ZS IS cant.1 ⟨k,kj⟩)).elim
    exact ⟨μ,mκ,mc,aμ⟩


include Z T in
theorem native_cofinal_reflect (h : FullMap W M) {F a b : W.Domain}
    (cf : M.IsCofinalOrdinalSequence J (h.map F) (h.map a) (h.map b)) :
    W.IsCofinalOrdinalSequence L F a b := by
  have inj := native_injection_reflect Z T h (cf.isSetInjectionFromTo Z)
  have fn := inj.1
  have ob := (KP.kp_ord_image_l (ZF.modelsKP T) K h.map h.inj h.full).mpr cf.1.1
  have oa := (KP.kp_ord_image_l (ZF.modelsKP T) K h.map h.inj h.full).mpr cf.isIncreasing.1.1.1
  have vals : W.IsOrdinalValuedSequence L F a :=
    ⟨⟨oa,fn.1,fn.2.1⟩,fun i ia d id=>ob.mem (fn.output_mem_of_pairMember id)⟩
  have ent (i d : W.Domain) : Rd_entry_d i d F ↔ Rd_entry_d (h.map i) (h.map d) (h.map F) :=
    image_entry_iff_l h.map h.inj h.full (KP.exists_pair (ZF.modelsKP T)) Z.1 i d F
  have lim : W.IsLimitOrdinal b := by
    let ρ : Env W 1 := ⟨fun _ => b,fun _ => b⟩
    exact (KP.limit0_sat_l (ZF.modelsKP T) ρ .newest).mp ((delta0_image_l h.map h.inj h.full (KP.limit0_delta_l _) ρ).mpr
      ((KP.limit0_sat_l K (image_env_l h.map ρ) .newest).mpr cf.1))
  refine ⟨lim,⟨vals,?_⟩,⟨ob,vals,?_⟩,fun _ _ _ id=>fn.output_mem_of_pairMember id⟩
  · intro i ia j ja ij d c id jc
    exact h.mem.mp (cf.isIncreasing.2 _ (h.mem.mpr ia) _ (h.mem.mpr ja) (h.mem.mpr ij) _ _
      ((ent i d).mp id) ((ent j c).mp jc))
  · obtain ⟨Q,qr⟩ := ZF.exists_range_of_setFunction T L fn.1 fn.2.1
    obtain ⟨R,rr,ru⟩ := cf.isLimit.2.2
    refine ⟨Q,qr,fun x=>⟨?_,?_⟩⟩
    · intro xb
      obtain ⟨d,dr,xd⟩ := (ru (h.map x)).mp (h.mem.mpr xb)
      obtain ⟨i,id⟩ := (rr d).mp dr
      have cfF := cf.isSetFunctionFromTo
      obtain ⟨i',_,rfl⟩ := (h.full a i).mp (cfF.input_mem_of_pairMember id)
      obtain ⟨d',_,rfl⟩ := (h.full b d).mp (cfF.output_mem_of_pairMember id)
      exact ⟨d',(qr d').mpr ⟨i',(ent i' d').mpr id⟩,h.mem.mp xd⟩
    · rintro ⟨d,dq,xd⟩
      obtain ⟨i,id⟩ := (qr d).mp dq
      exact ob.transitive d (fn.output_mem_of_pairMember id) x xd

include T in
theorem first_cardinal_regular (AC : W.Models ZFC) {v b : W.Domain}
    (hv : W.IsOmega v) (first : W.IsCardinalSuccessor L b v) :
    W.IsRegularCardinal L b := by
  obtain ⟨c,hart⟩ := ZF.exists_hartogsNumber T L v
  obtain ⟨f,fj⟩ := ZF.exists_identityBijection T L v
  have vc := (hart.2 v (hv.isOrdinal (ZF.modelsKP T))).mpr ⟨f,fj.1⟩
  have eq := (first.2.2 c (hart.isCardinal T L) vc).resolve_right
    (fun bc=>no_injection_first_omega T hv first ((hart.2 b first.1.1).mp bc))
  exact eq.symm ▸ ZFC.hartogs_regular_l L AC hv ⟨ZF.omega_cardinal_l L T hv,f,fj.1⟩ hart

include Z S T in
theorem relative_regular_of_countable_transfer (ACT : W.Models ZFC)
    {w : M.Domain} {κ : V.Domain} {v b : W.Domain}
    (e : FullMap V M) (h : FullMap W M)
    (hw : M.IsOmega w) (hv : W.IsOmega v) (first : W.IsCardinalSuccessor L b v)
    (same : e.map κ=h.map b) (ct : M.CardinalLessOrEqual J (e.map κ) w)
    (transfer : ∀ c : V.Domain,∀ η : M.Domain,M.IsOrdinal η → M.CardinalLessOrEqual J η w →
      M.MemberSubset (e.map c) η → ∃ d : W.Domain,h.map d=e.map c) :
    V.IsRegularCardinal I κ := by
  have card := cardinal_transfers_down_countable Z S T e h hw hv first same ct transfer
  have reg := first_cardinal_regular T ACT hv first
  have lim : V.IsLimitOrdinal κ := by
    let ρ : Env V 1 := ⟨fun _ => κ,fun _ => κ⟩
    let σ : Env W 1 := ⟨fun _ => b,fun _ => b⟩
    have limM := (KP.limit0_sat_l K (image_env_l h.map σ) .newest).mp
      ((delta0_image_l h.map h.inj h.full (KP.limit0_delta_l _) σ).mp
        ((KP.limit0_sat_l (ZF.modelsKP T) σ .newest).mpr reg.isLimitOrdinal))
    exact (KP.limit0_sat_l (ZF.modelsKP S) ρ .newest).mp
      ((delta0_image_l e.map e.inj e.full (KP.limit0_delta_l _) ρ).mpr
        ((KP.limit0_sat_l K (image_env_l e.map ρ) .newest).mpr (by
          change M.IsLimitOrdinal (e.map κ)
          rw [same]
          exact limM)))
  refine ⟨card,lim.hasCofinalOrdinalSequence_self S I,fun α ⟨F,cf⟩=>?_⟩
  rcases Structure.IsOrdinal.trichotomy S.1 card.1 cf.isIncreasing.1.1.1
    (KP.difference_exists_d (ZF.modelsKP S)) (KP.intersection_exists_d (ZF.modelsKP S) κ α) with eq|lt|gt
  · exact .inl (S.1.eq_of_same_members κ α eq)
  · exact .inr lt
  · exfalso
    have sub t (tF : V.mem t F) : ∃ a b,V.mem a κ ∧ V.mem b κ ∧ KPair_d V t a b := by
      obtain ⟨a,b,p⟩ := cf.isSetFunctionFromTo.1.1 t tF
      exact ⟨a,b,card.1.transitive α gt a (cf.isSetFunctionFromTo.input_mem_of_pairMember ⟨t,p,tF⟩),
        cf.isSetFunctionFromTo.output_mem_of_pairMember ⟨t,p,tF⟩,p⟩
    obtain ⟨G,eg⟩ := countable_ordinal_relation_reflect Z S T e h hw card.1 first.1.1 same ct sub transfer
    obtain ⟨a,ab,ea⟩ := (h.full b (e.map α)).mp (same ▸ e.mem.mpr gt)
    have raw := image_cofinal_sequence_l S Z e.map e.inj e.full cf
    have actual : M.IsCofinalOrdinalSequence J (h.map G) (h.map a) (h.map b) := by
      rw [eg,ea,←same]; exact raw
    have cf' := native_cofinal_reflect Z T h actual
    exact (reg.2.2 a ⟨G,cf'⟩).elim (fun eq=>reg.1.1.wellOrder.linear.irrefl a (eq ▸ ab) (eq ▸ ab))
      (fun ba=>KP.mem_irrefl_d (ZF.modelsKP T) b (reg.1.1.transitive a ab b ba))
#print axioms native_cofinal_reflect
#print axioms first_cardinal_regular
#print axioms relative_regular_of_countable_transfer
#print axioms relative_strong_limit_of_column_cover
#print axioms reflected_power_family_not_large
#print axioms no_injection_first_omega
#print axioms below_first_omega_countable
#print axioms cardinal_transfers_down_countable
#print axioms native_injection_reflect
end UltimateL.RouteCol
