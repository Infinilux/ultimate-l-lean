import UBVopenkaWeightedName
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

theorem vp_actual_filter_meets {B R z : (N).Domain} {H D p : M.Domain}
    (generic : Generic_d N B R z (fun q => M.mem q.val H))
    (Hsub : M.MemberSubset H B.val) (Dhod : Hb_d S D) (pp : M.mem p H)
    (dense : Dense_d M B.val R.val z.val (fun q => M.mem q D) p) :
    ∃ q,M.mem q H ∧ M.mem q D := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  let p' : (N).Domain := ⟨p,ha_trans_l B.property (Hsub p pp)⟩
  let D' : (N).Domain := ⟨D,Dhod⟩
  have entry (a b : (N).Domain) := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 a b R
  have den : Dense_d N B R z (fun q => (N).mem q D') p' := by
    intro q hq
    obtain ⟨r,hr,rd⟩ := dense q.val ⟨hq.1,fun eq => hq.2.1 (Subtype.ext eq),(entry q p').mp hq.2.2⟩
    let r' : (N).Domain := ⟨r,ha_trans_l B.property hr.1⟩
    exact ⟨r',⟨hr.1,fun eq => hr.2.1 (congrArg (fun x : (N).Domain => x.val) eq),
      (entry r' q).mpr hr.2.2⟩,rd⟩
  obtain ⟨q,qH,qD⟩ := generic.meets p' pp D' den
  exact ⟨q.val,qH,qD⟩

theorem vp_filter_pair {B R z : (N).Domain} {H p q : M.Domain}
    (generic : Generic_d N B R z (fun q => M.mem q.val H)) (Hsub : M.MemberSubset H B.val)
    (pH : M.mem p H) (qH : M.mem q H) :
    ∃ r,M.mem r H ∧ Rd_entry_d r p R.val ∧ Rd_entry_d r q R.val := by
  let p' : (N).Domain := ⟨p,ha_trans_l B.property (Hsub p pH)⟩
  let q' : (N).Domain := ⟨q,ha_trans_l B.property (Hsub q qH)⟩
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  have entry (a b : (N).Domain) := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 a b R
  obtain ⟨r,rH,rp,rq⟩ := generic.directed p' q' pH qH
  exact ⟨r.val,rH,(entry r p').mp rp,(entry r q').mp rq⟩

theorem vp_filter_nonzero {B R z : (N).Domain} {H p : M.Domain}
    (generic : Generic_d N B R z (fun q => M.mem q.val H)) (Hsub : M.MemberSubset H B.val)
    (pH : M.mem p H) : p≠z.val := by
  let p' : (N).Domain := ⟨p,ha_trans_l B.property (Hsub p pH)⟩
  exact fun eq => (generic.proper p' pH).2 (Subtype.ext eq)

/-- Every actual HOD-generic filter produces a true Baire real under
the literal digit code. Its membership in A is proved separately via
the truth lemma for an ∞-Borel payoff. -/
theorem vp_generic_real {w R A C L z O T H x : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R) (ad : Ob_d S A)
    (carrier : VpCarrier Z S A C) (law : VpOrder Z S A C L) (name : VpName Z S A C w T)
    (bottom : VpCode Z S A z O) (empty : ∀ y,¬ M.mem y O)
    {B R' z' : (N).Domain} (eqB : B.val=C) (eqR : R'.val=L) (eqz : z'.val=z)
    (generic : Generic_d N B R' z' (fun q => M.mem q.val H))
    (Hsub : M.MemberSubset H C)
    (value : ∀ k,M.mem k x ↔ ∃ q,M.mem q H ∧ Rd_entry_d q k T) :
    M.mem x R := by
  have read n m : Rd_entry_d n m x ↔ ∃ q,M.mem q H ∧ VpDigit Z S A C w q n m := by
    constructor
    · rintro ⟨k,pair,kx⟩
      obtain ⟨q,qH,qk⟩ := (value k).mp kx
      obtain ⟨n',m',pair',yes⟩ := (name.1 q k).mp qk
      obtain ⟨en,em⟩ := J.injective pair' pair
      subst n'
      subst m'
      exact ⟨q,qH,yes⟩
    · rintro ⟨q,qH,yes⟩
      obtain ⟨k,pair⟩ := J.total n m
      exact ⟨k,pair,(value k).mpr ⟨q,qH,(name.1 q k).mpr ⟨n,m,pair,yes⟩⟩⟩
  have total n (nw : M.mem n w) : ∃ m,M.mem m w ∧ Rd_entry_d n m x := by
    obtain ⟨D,od,dr,dense⟩ := vp_digits_dense_od Z real sub ad carrier law bottom empty nw
    obtain ⟨p,pH⟩ := generic.inhabited
    have Dh : Hb_d S D := ha_of_members_l Z (oa_bracket_l.mpr od) fun q qD => by
      obtain ⟨m,h⟩ := (dr q).mp qD
      exact ha_ordinal_l Z false S (((carrier q).mp h.1).elim fun B code => vp_code_ordinal Z code)
    have den : Dense_d M B.val R'.val z'.val (fun q => M.mem q D) p.val := by
      rw [eqB,eqR,eqz]
      exact dense p.val (Hsub p.val pH)
    obtain ⟨q,qH,qD⟩ := vp_actual_filter_meets Z S generic (eqB.symm ▸ Hsub) Dh pH den
    obtain ⟨m,h⟩ := (dr q).mp qD
    exact ⟨m,h.2.2.1,(read n m).mpr ⟨q,qH,h⟩⟩
  have single n m m' (nm : Rd_entry_d n m x) (nm' : Rd_entry_d n m' x) : m=m' := by
    obtain ⟨q,qH,qc,_,_,D,d,_,dm⟩ := (read n m).mp nm
    obtain ⟨r,rH,rc,_,_,E,e,_,em⟩ := (read n m').mp nm'
    obtain ⟨s,sH,sq,sr⟩ := vp_filter_pair Z S generic (eqB.symm ▸ Hsub) qH rH
    have sc := Hsub s sH
    obtain ⟨F,f⟩ := (carrier s).mp sc
    have fd := (vp_le_read Z f d).mp ((law.1 s q).mp (eqR ▸ sq)).2.2
    have fe := (vp_le_read Z f e).mp ((law.1 s r).mp (eqR ▸ sr)).2.2
    have nonempty : ∃ y,M.mem y F := by
      apply Classical.byContradiction
      intro no
      have eq : F=O := Z.1.eq_of_same_members _ _ fun y => ⟨fun h => (no ⟨y,h⟩).elim,fun h => (empty y h).elim⟩
      subst F
      exact vp_filter_nonzero Z S generic (eqB.symm ▸ Hsub) sH
        ((vp_code_index_unique Z f bottom).trans eqz.symm)
    obtain ⟨y,yF⟩ := nonempty
    have yf := (real.2 y).mp (sub y (f.1 y yF))
    exact yf.1.2 n m m' (dm y (fd y yF)) (em y (fe y yF))
  apply (real.2 x).mpr
  refine ⟨⟨?_,single⟩,?_,total⟩
  · intro k kx
    obtain ⟨q,qH,qk⟩ := (value k).mp kx
    obtain ⟨n,m,pair,_⟩ := (name.1 q k).mp qk
    exact ⟨n,m,pair⟩
  · intro n
    constructor
    · intro nw
      obtain ⟨m,_,nm⟩ := total n nw
      exact ⟨m,nm⟩
    · rintro ⟨m,nm⟩
      obtain ⟨q,_,h⟩ := (read n m).mp nm
      exact h.2.1

#print axioms vp_generic_real
end UltimateL.HODSeat.RelativeDegree.Vopenka
