import UltimateL_CaptureInitial
import UltimateL_ActualGeneric

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CoveringInternal
open UltimateL.CollapseTrace
open UltimateL.GenericCriterion

universe u v
variable {D : Structure.{u}} {M : Structure.{v}} (C : D.Models ZFC)
  {a : Parameters D} (na : Nonempty {x // D.mem x a.thetaRank})
  {j : M.Domain → (rt_model_l a.thetaRank na).Domain}
  (pe : Pe_d (M := M) (N := rt_model_l a.thetaRank na) j)
  (c : M.Models ZFC) (n : (rt_model_l a.thetaRank na).Models ZF)
  {p δ ω v r E b : M.Domain} {P R X W : D.Domain} {K : D.Domain → Prop}
local notation "V" => rt_model_l a.thetaRank na
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Zc" => ZFC.models_zf_l c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "J" => kp_pair_l (ZF.modelsKP n)
local notation "G" => Induced M (rt_model_l a.thetaRank na) j p

/-- Only the soundness direction is required. In particular this
is witnessed by each actual internal poset in an arbitrary model. -/
structure SoundSide (a : Parameters D) {𝒞 : OrderedPairConvention} (i : 𝒞.Interpretation D)
    (P R : D.Domain) : Prop where
  sound : ∀ X, D.mem X P → a.HighCond i X
  stronger : ∀ X Y, Entry_d D X Y R → EndExt D a.delta (V_d i) X Y

theorem sound_upper (up : a.Upper I W P R) : SoundSide a I P R :=
  ⟨fun _ => up.sound Z, fun _ _ h => ((up.graph _ _).mp h).2.2⟩

theorem sound_side (side : Side a I P R) : SoundSide a I P R :=
  ⟨fun X => (side.carrier X).mp, fun _ _ h => ((side.order _ _).mp h).2.2⟩

include pe n in
/-- Every internally finite tuple drawn from j″U belongs to the range
of j for U below the tower rank. End extension gives a single stage
containing the entire seed; internal induction takes place in D,
not in the external union and not over host numerals. -/
theorem lift_seed_tuple (data : a.RankData I)
    (side : SoundSide a I P R) (gen : Generic_d D P R P K)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK D K x.val)
    (jw : (j ω).val = a.omega) (jv : (j v).val = a.towerRank)
    {U : M.Domain} (uv : M.mem U v)
    (t : (V).Domain) (seed : ∀ x, (V).mem x t ↔ image M V j U x)
    (d s : (V).Domain) (hd : (V).mem d (j ω)) (hs : (V).IsSetFunctionFromTo J s d t) :
    ∃ u, j u = s := by
  obtain ⟨X,kx,ux⟩ := (range (j U)).mp ⟨U,rfl⟩
  have hx := side.sound X (gen.proper X kx).1
  have hh := add_omega_limit I Z data.towerData.omega data.thetaRegular.isCardinal.1 data.highSum
  have ut : D.mem (j U).val a.towerRank := by
    rw [← jv]
    exact (mem_iff pe U v).mp uv
  obtain ⟨β,bx,bd,B,rb,ub⟩ := old_low C data.highRank hh.2 hx.1
    (hx.2.1 a.delta (by simp [Parameters.highNames])) ux data.towerData.rank
    data.towerData.limit ut
  have tr := v_transitive_l I data.middleRank
  have tx : D.MemberSubset t.val X := by
    intro y hy
    let y' : (V).Domain := ⟨y,tr _ t.property _ hy⟩
    obtain ⟨z,zu,zy⟩ := (seed y').mp hy
    obtain ⟨Y,ky,yy⟩ := (range y').mp ⟨z,zy⟩
    obtain ⟨H,_,h₁,h₂⟩ := gen.directed X Y kx ky
    have yu : (V).mem y' (j U) := zy ▸ (mem_iff pe z U).mp zu
    exact (side.stronger H X h₁).2 y
      ⟨β,bx,bd,B,rb,v_transitive_l I rb _ ub _ yu⟩ ((side.stronger H Y h₂).1 y yy)
  have fn : D.IsSetFunctionFromTo I s.val d.val t.val :=
    (rt_function_from_l tr na Z.1 (KP.exists_pair (ZF.modelsKP Z))
      (rank_pairs Z data.middleRank data.thetaRegular.isLimitOrdinal) s d t).mp hs
  have sa := v_transitive_l I data.highRank a.thetaRank
    (ZF.v_mem_l I Z data.middleRank data.highRank hh.1) s.val s.property
  have dw : D.mem d.val a.omega := by rw [← jw]; exact hd
  exact (range s).mpr ⟨X,kx,internal_tuple_mem Z data.towerData.omega data.highRank hx.1
    sa dw (fn.mono_target_l I tx)⟩

end UltimateL.CaptureModel

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CoveringInternal
open UltimateL.CollapseTrace

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {j : M.Domain → N.Domain}
    (e : Pe_d (M := M) (N := N) j) (m : M.Models KP) (n : N.Models KP)
include e in
theorem image_closed_lifted {ω Z S F : M.Domain} {t : N.Domain}
    (pull : ∀ d s, N.mem d (j ω) → N.IsSetFunctionFromTo (kp_pair_l n) s d t → ∃ u, j u = s)
    (fn : M.IsSetFunctionFromTo (kp_pair_l m) F S Z)
    (ht : ∀ x, N.mem x t ↔ image M N j Z x) :
    Fs_closed_d (kp_pair_l n) (j ω) (j F) t := by
  intro d s x hd hs sx
  obtain ⟨r,rfl⟩ := pull d s hd hs
  let ρ : Env M 3 := ⟨fun i => [F,S,Z].get i, fun _ => F⟩
  have mapped : N.IsSetFunctionFromTo (kp_pair_l n) (j F) (j S) (j Z) :=
    (Formula.satisfies_isFunctionFromTo_iff (kp_pair_l n) n.1 (image_env_l j ρ)
      .newest (.bound 1) (.bound 2)).mp
    ((e (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 1) (.bound 2))
      (by simp -implicitDefEqProofs) ρ).mp
      ((Formula.satisfies_isFunctionFromTo_iff (kp_pair_l m) m.1 ρ .newest
        (.bound 1) (.bound 2)).mpr fn))
  obtain ⟨y, hy, ry⟩ := fn.2.2 r ((mem_iff e r S).mpr (mapped.input_mem_of_pairMember sx))
  exact (ht x).mpr ⟨y, hy, mapped.1.2 (j r) (j y) x (edge_map e m n ry) sx⟩


section Tower
variable (zf : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP zf)

include e n in
theorem induced_directed_lifted {ω δ V P a b : M.Domain}
    (hw : M.IsOmega ω) (pull : ∀ U, M.mem U V → ∀ t, (∀ x, N.mem x t ↔ image M N j U x) →
      ∀ d s, N.mem d (j ω) → N.IsSetFunctionFromTo (kp_pair_l n) s d t → ∃ u, j u = s)
    (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (carrier : Ft_carrier_d I ω V P ∨ Ct_carrier_d I ω V P)
    (ha : Induced M N j P a) (hb : Induced M N j P b) :
    ∃ c, Induced M N j P c ∧ Ft_le_d (M := M) c a ∧ Ft_le_d (M := M) c b := by
  obtain ⟨ap, X, ua, sa⟩ := ha
  obtain ⟨bp, Y, ub, sb⟩ := hb
  have refines : Ft_refines_d I ω V P :=
    carrier.elim (fun h => h.refines_l I) (fun h => h.refines_l I)
  have ca := refines.valid a ap
  have cb := refines.valid b bp
  obtain ⟨Z, join⟩ := KP.exists_unionOfTwo (ZF.modelsKP zf) X Y
  have xz : M.MemberSubset X Z := fun x hx => (join x).mpr (Or.inl hx)
  have yz : M.MemberSubset Y Z := fun x hx => (join x).mpr (Or.inr hx)
  obtain ⟨c, pair⟩ := pair_meet_exists zf X Y Z a b
  obtain ⟨t, ht, seed⟩ := pair_meet_seed e n join pair sa sb
  obtain ⟨S, space⟩ := ZF.fseq_space_exists_l I zf hw Z
  have hx := ft_support_rank_l I zf rank ca.1 ua
  have hy := ft_support_rank_l I zf rank cb.1 ub
  obtain ⟨U, hU, xu, yu⟩ := v_joint_bound_l I rank hx hy
  have hz := v_subset_mem_l I rank hU (fun x h => ((join x).mp h).elim (xu x) (yu x))
  have stationary : Fs_stationary_d I ω Z S c := by
    refine ⟨space,fun z h => ((pair z).mp h).1,inhabited_of_image e ht,?_⟩
    intro F hF
    exact (closed_hit_iff e (ZF.modelsKP zf) n ω F c).mpr
      ⟨t,ht,image_closed_lifted e (ZF.modelsKP zf) n (pull Z hz t seed) hF seed⟩
  have uc := stationary.union_l I zf hw
  obtain ⟨Q, hQ⟩ := ZF.exists_powerSet zf Z
  have hc : M.mem c V := v_subset_mem_l I rank (v_power_mem_l I rank limit hz hQ)
    (fun z h => (hQ z).mpr ((pair z).mp h).1)
  have full : Ft_cond_d I ω V c := ⟨hc, Z, S, uc, stationary⟩
  have cp : M.mem c P := by
    rcases carrier with f | q
    · exact (f c).mpr full
    · refine (q c).mpr ⟨full, ?_⟩
      intro z h
      obtain ⟨sub, ⟨u, hu, zu⟩, v, hv, zv⟩ := (pair z).mp h
      have zz : Sp_inter_d (M := M) Z z z := fun x =>
        ⟨fun h' => ⟨h', sub x h'⟩, And.left⟩
      exact ct_trace_countable_l I zf hw join zz zu zv
        (((q a).mp ap).2 u hu) (((q b).mp bp).2 v hv)
  exact ⟨c, ⟨cp, Z, uc, t, ht, seed⟩,
    ⟨Z, X, uc, ua, xz, fun z h => ((pair z).mp h).2.1⟩,
    ⟨Z, Y, uc, ub, yz, fun z h => ((pair z).mp h).2.2⟩⟩


end Tower
end UltimateL.CaptureModel

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CoveringInternal
open UltimateL.CollapseTrace
open UltimateL.GenericCriterion

universe u v
variable {D : Structure.{u}} {M : Structure.{v}} (C : D.Models ZFC)
  {a : Parameters D} (na : Nonempty {x // D.mem x a.thetaRank})
  {j : M.Domain → (rt_model_l a.thetaRank na).Domain}
  (pe : Pe_d (M := M) (N := rt_model_l a.thetaRank na) j)
  (c : M.Models ZFC) (n : (rt_model_l a.thetaRank na).Models ZF)
  {p δ ω v r E b : M.Domain} {P R X W : D.Domain} {K : D.Domain → Prop}
local notation "V" => rt_model_l a.thetaRank na
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "Zc" => ZFC.models_zf_l c
local notation "Ic" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))
local notation "J" => kp_pair_l (ZF.modelsKP n)
local notation "G" => Induced M (rt_model_l a.thetaRank na) j p

include pe c n
theorem local_generic_internal (side : SoundSide a I P R) (gen : Generic_d D P R P K) (data : a.RankData I)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK D K x.val)
    (sg : CapturesAll a I (unionK D K))
    (jw : (j ω).val = a.omega) (jv : (j v).val = a.towerRank)
    (tower : Tower Ic a.kind ω δ v p r) :
    Generic_d M p r p G := by
  have hits (E) (ma : Maximal M p r p E) := local_meets C na pe c n data range sg jw jv tower ma
  obtain ⟨A,ma,_⟩ := maximal_in_dense c tower.order (E := p)
    (fun q hq hn => ⟨q,below_refl_l tower.order hq hn,hq⟩)
  obtain ⟨x,_,gx⟩ := hits A ma
  refine generic_of_maximal c tower.order ?_ ⟨x,gx⟩ ?_ ?_ hits
  · intro q hq
    exact ⟨hq.1,fun h => KP.mem_irrefl_d (ZF.modelsKP Zc) p (h ▸ hq.1)⟩
  · intro q t gq tp qt
    exact induced_upward pe (ZF.modelsKP n) (ZF.modelsKP Zc) gq tp
      ((tower.graph q t).mp qt).2.2
  · intro q t gq gt
    have car : Ft_carrier_d Ic ω v p ∨ Ct_carrier_d Ic ω v p := by
      have h := tower.carrier
      cases e : a.kind <;> rw [e] at h
      · exact .inl h
      · exact .inr h
    obtain ⟨s,gs,sq,st⟩ := induced_directed_lifted pe (ZF.modelsKP n) Zc tower.omega
      (fun _ => lift_seed_tuple C na pe n data side gen range jw jv) tower.limit
      tower.rank car gq gt
    exact ⟨s,gs,(tower.graph s q).mpr ⟨gs.1,gq.1,sq⟩,(tower.graph s t).mpr ⟨gs.1,gt.1,st⟩⟩

theorem lemma_2_15_internal (data : a.RankData I)
    (side : Side a I P R) (gen : Generic_d D P R P K) (lift : CaptureLift a I)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK D K x.val)
    (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta) :
    ∃ ω v r, (j ω).val = a.omega ∧ (j v).val = a.towerRank ∧
      Tower Ic a.kind ω δ v p r ∧ Generic_d M p r p G := by
  obtain ⟨w,t,r,jw,jt,tow⟩ := local_tower C na pe c n data jp cut
  exact ⟨w,t,r,jw,jt,tow,local_generic_internal C na pe c n (sound_side C side) gen data range
    (corollary_2_9_native C data side gen lift) jw jt tow⟩



omit pe c n in
theorem stable_capture_named {p : D.Domain} (data : a.RankData I)
    (up : a.Upper I W P R) (gen : Generic_d D P R P K)
    (kx : K X) (hp : D.mem p a.towerRank)
    (cap : Capture.captures (towerSupport D) (towerMember D) (members D X) p) :
    Capture.captures (towerSupport D) (towerMember D) (unionK D K) p := by
  have hx := up.sound Z (gen.proper X kx).1
  have lim := (add_omega_limit I Z data.towerData.omega
    data.thetaRegular.isCardinal.1 data.highSum).2
  obtain ⟨β,bx,bd,W,rv,pw⟩ := old_low C data.highRank lim hx.1
    (hx.2.1 a.delta (by simp [Parameters.highNames])) cap.1 data.towerData.rank
    data.towerData.limit hp
  have tr := v_transitive_l I rv
  have eq : Capture.trace (unionK D K) (towerSupport D p) =
      Capture.trace (members D X) (towerSupport D p) := by
    apply Capture.trace_eq
    rintro x ⟨t,tp,xt⟩
    refine ⟨?_, fun h => ⟨X,kx,h⟩⟩
    rintro ⟨Y,ky,xy⟩
    obtain ⟨H,_,hx,hy⟩ := gen.directed X Y kx ky
    exact ((up.graph H X).mp hx).2.2.2 x
      ⟨β,bx,bd,W,rv,tr _ (tr _ pw _ tp) _ xt⟩ (((up.graph H Y).mp hy).2.2.1 x xy)
  exact ⟨⟨X,kx,cap.1⟩,eq.symm ▸ cap.2⟩


def NamedCaptureLift (C : D.Models ZFC) (a : Parameters D) (P : D.Domain) : Prop :=
  ∀ E, TowerPredense (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) a.kind a.omega a.towerRank E →
    Sub D E a.towerRank → ∀ X, D.mem X P → D.mem E X →
      ∃ Y, D.mem Y P ∧ EndExt D a.delta (V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))) Y X ∧
        Ch_capture_d E Y

omit pe c n in
theorem corollary_2_9_named (data : a.RankData I)
    (up : a.Upper I W P R) (gen : Generic_d D P R P K) (lift : NamedCaptureLift C a P) :
    CapturesAll a I (unionK D K) := by
  rintro E pred sub ⟨X,kx,ex⟩
  obtainₛ B,read := ⟪Y ∈ P | Ch_capture_d(E,Y)⟫
  have den : Dense_d D P R P (fun Y => D.mem Y B) X := by
    intro T tx
    have xt := ((up.graph T X).mp tx.2.2).2.2.1
    obtain ⟨Y,yp,ext,cap⟩ := lift E pred sub T tx.1 (xt E ex)
    exact ⟨Y,⟨yp,fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ yp),
      (up.graph Y T).mpr ⟨yp,tx.1,ext⟩⟩,(read Y).mpr ⟨yp,cap⟩⟩
  obtain ⟨Y,ky,yb⟩ := gen.meets X kx B den
  obtain ⟨q,qe,cap⟩ := capture_iff_meets.mp ((read Y).mp yb).2
  exact ⟨q,qe,stable_capture_named C data up gen ky (sub q qe) cap⟩


theorem lemma_2_15_named (data : a.RankData I)
    (up : a.Upper I W P R) (gen : Generic_d D P R P K) (lift : NamedCaptureLift C a P)
    (range : ∀ x, (∃ t, j t = x) ↔ unionK D K x.val)
    (jp : (j p).val = a.tower) (cut : (j δ).val = a.delta) :
    ∃ ω v r, (j ω).val = a.omega ∧ (j v).val = a.towerRank ∧
      Tower Ic a.kind ω δ v p r ∧ Generic_d M p r p G := by
  obtain ⟨w,t,r,jw,jt,tow⟩ := local_tower C na pe c n data jp cut
  exact ⟨w,t,r,jw,jt,tow,local_generic_internal C na pe c n (sound_upper C up) gen data range
    (corollary_2_9_named C data up gen lift) jw jt tow⟩


end UltimateL.CaptureModel
