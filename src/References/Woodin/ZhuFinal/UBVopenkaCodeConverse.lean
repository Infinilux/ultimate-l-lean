import UBVopenkaActualCode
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

/-- The actual digit name has no false generic output. This supplies
the generic code (not the strong generic code) in the relative model
using a literal fixed ∞-Borel formula and the actual forcing truth
lemma, not an assumption that the payoff is already Suslin. -/
theorem vp_generic_output_in {w R A C L z O T : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R) (od : Ob_d S A)
    (ss : ∀ α,M.mem α S → M.IsOrdinal α)
    (carrier : VpCarrier Z S A C) (law : VpOrder Z S A C L)
    (bottom : VpCode Z S A z O) (empty : ∀ y,¬ M.mem y O)
    (name : VpName Z S A C w T)
    {B R' z' b D : (N).Domain} (eqB : B.val=C) (eqR : R'.val=L)
    (eqz : z'.val=z) (eqD : D.val=T) (top : VpCode Z S A b.val A)
    (order : Cond_order_d N B R' z')
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∀ H y, M.MemberSubset H C →
      Generic_d N B R' z' (fun q => M.mem q.val H) →
      (∀ k,M.mem k y ↔ ∃ q,M.mem q H ∧ Rd_entry_d q k T) → M.mem y A := by
  intro H y Hsub g output
  have yr := vp_generic_real Z S real sub od carrier law name bottom empty eqB eqR eqz g Hsub output
  have hb := vp_top_accepted Z S carrier law eqB eqR top g
  have bb := (g.proper b hb).1
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  let w' : (N).Domain := ⟨w,ha_ordinal_l Z false S (real.1.isOrdinal K)⟩
  obtain ⟨P,prod⟩ := KP.kprod_exists_l (ZF.modelsKP W) w' w'
  have typed p (pd : (N).mem p D) : ∃ q k,(N).mem q B ∧ (N).mem k P ∧ KPair_d N p q k := by
    have pd' : M.mem p.val T := eqD ▸ pd
    obtain ⟨q,k,pair⟩ := name.2 p.val pd'
    obtain ⟨n,m,nm,yes⟩ := (name.1 q k).mp ⟨p.val,pair,pd'⟩
    obtain ⟨q',k',pair',eqQ,eqK⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full pair
    obtain ⟨n',m',nm',eqN,eqM⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full
      (show KPair_d M (e.map k') n m from eqK.symm ▸ nm)
    change q'.val=q at eqQ
    change n'.val=n at eqN
    change m'.val=m at eqM
    exact ⟨q',k',show M.mem q'.val B.val from eqB.symm ▸ (eqQ.symm ▸ yes.1),
      (prod k').mpr ⟨n',show M.mem n'.val w from eqN.symm ▸ yes.2.1,m',
      show M.mem m'.val w from eqM.symm ▸ yes.2.2.1,nm'⟩,pair'⟩
  obtain ⟨τ,nt,rows⟩ := weighted_relation_name W bb typed
  let s : (N).Domain := ⟨S,ha_of_members_l Z (oa_bracket_l.mpr (ob_parameter_l Z S))
    (fun a h => ha_ordinal_l Z false S (ss a h))⟩
  obtain ⟨σ,ck,ns,_⟩ := zf_check_l N W bb s
  obtain ⟨y',vy'⟩ := hod_val_total Z S (H:=H) nt
  obtain ⟨x,tx⟩ := name_value_l (R:=R') (z:=z') (U:=fun q => M.mem q.val H) nt
  have val := weighted_name_actual_value Z S order g hb rows tx vy'
  have eqY : y'=y := Z.1.eq_of_same_members _ _ fun k =>
    (val k).trans ((show (∃ q,M.mem q H ∧ Rd_entry_d q k D.val) ↔ M.mem k y from eqD.symm ▸ (output k).symm))
  subst y'
  apply Classical.byContradiction
  intro non
  have no : ¬ Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ) :=
    fun yes => non ((pay y yr).mpr yes)
  obtain ⟨p,pH,force⟩ := (vp_forcing_payoff Z S order g (eqB.symm ▸ Hsub) hb rfl ck ns nt vy' φ closed false).mpr no
  have pc := Hsub p.val pH
  obtain ⟨F,f⟩ := (carrier p.val).mp pc
  have pn := vp_filter_nonzero Z S g (eqB.symm ▸ Hsub) pH
  have someY : ∃ u,M.mem u F := by
    apply Classical.byContradiction
    intro h
    have eq : F=O := Z.1.eq_of_same_members _ _ fun u =>
      ⟨fun uF => (h ⟨u,uF⟩).elim,fun uO => (empty u uO).elim⟩
    subst F
    exact pn ((vp_code_index_unique Z f bottom).trans eqz.symm)
  obtain ⟨u,uF⟩ := someY
  have ua := f.1 u uF
  obtain ⟨H',H'sub,point,g'⟩ := vp_point_actual_filter Z S od ua carrier law bottom empty eqB eqR eqz
  have pH' : M.mem p.val H' := (point p.val).mpr ⟨pc,F,f,uF⟩
  have hb' := vp_top_accepted Z S carrier law eqB eqR top g'
  obtain ⟨u',vu'⟩ := hod_val_total Z S (H:=H') nt
  obtain ⟨a,ta⟩ := name_value_l (R:=R') (z:=z') (U:=fun q => M.mem q.val H') nt
  have vu := weighted_name_actual_value Z S order g' hb' rows ta vu'
  have sameVal := vp_point_output Z S real od sub ua carrier name point (fun k =>
    (vu k).trans (show (∃ q,M.mem q H' ∧ Rd_entry_d q k D.val) ↔
      ∃ q,M.mem q H' ∧ Rd_entry_d q k T from eqD.symm ▸ Iff.rfl))
  subst u'
  have bad := (vp_forcing_payoff Z S order g' (eqB.symm ▸ H'sub) hb' rfl ck ns nt vu' φ closed false).mp
    ⟨p,pH',force⟩
  exact bad ((pay u (sub u ua)).mp ua)

#print axioms vp_generic_output_in
end UltimateL.HODSeat.RelativeDegree.Vopenka
