import UltimateL_WoodinAlignedPrefixValues
import UltimateL_WoodinMovedPrefixProbe
import UltimateL_PrelimAligned

/-! # On the actual moved native prefix at once

Use the *same* ground realization to lift the native elementary map and
to retrieve the outer probe names. The larger auxiliary budget covers
the prefix forcing itself; the outcome covers the specified smaller
budget, whose copied ordinal lies below the moved supercompact. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim
universe u
variable {M N : Structure.{u}} {CM : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ θ T V w : M.Domain} {j c : M.Domain → N.Domain} {s W π σ : N.Domain}
variable (seed : Seed CM CN δ T j s) (cut : CutCopy M N T j s W π σ c)
variable (sc : UltimateL.Intro.SupercompactAt I δ) (crit : V_d I δ V)
    (rank : V_d I θ T) (lim : M.IsLimitOrdinal θ) (vt : M.mem V T)
variable (nT : Nonempty {x // M.mem x T}) (nJ : Nonempty {x // N.mem x (j T)})
local_alias "D" => rt_model_l T nT
local_alias "A" => rt_model_l (j T) nJ
variable (CD : D.Models ZFC) (CA : A.Models ZFC)
local_alias "ZD" => ZFC.models_zf_l CD
local_alias "ZA" => ZFC.models_zf_l CA
local_alias "IA" => kp_pair_l (ZF.modelsKP ZA)
variable (a : FullMap A M) (all : ∀ x, M.mem x T → ∃ y : A.Domain, y.val = c x ∧ a.map y = x)
variable {P R d : D.Domain} (dv : d.val = δ) (pV : M.mem P.val V) (rV : M.mem R.val V)
variable (O : Cond_order_d D P R P) {H : M.Domain → Prop} (gen : Generic_d M P.val R.val P.val H)
    (gD : Generic_d D P R P (fun q => H q.val))
local_alias "Born" => extension_l D ZD P R P (fun q => H q.val)
local_alias "Outer" => extension_l M Z P.val R.val P.val H

private theorem small_critical_member (hw : M.IsOmega w) (wd : M.mem w δ)
    (sc : UltimateL.Intro.SupercompactAt I δ) {x : M.Domain} (xV : M.mem x V)
    (vδ : V_d I δ V) : M.CardinalLess I x δ := by
  obtain ⟨reg,strong,_⟩ := UltimateL.Prelim.inaccessible CM sc
  obtain ⟨μ,mδ,f,hf⟩ := ZFC.inaccessible_member_small_l CM hw wd reg strong vδ xV
  obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive μ mδ)
  refine ⟨ZF.exists_compositionInjection Z I hf hg,?_⟩
  intro eq
  obtain ⟨i,hi⟩ := eq.symm Z I
  exact ZF.cardinal_not_le_member_l I Z reg.isCardinal mδ (ZF.exists_compositionInjection Z I hi.1 hf)

theorem realized_native_prefix_comparison
    (cut : CutCopy M N T j s W π σ c) (sc : UltimateL.Intro.SupercompactAt I δ)
    (crit : V_d I δ V) (rank : V_d I θ T) (lim : M.IsLimitOrdinal θ) (vt : M.mem V T)
    (all : ∀ x, M.mem x T → ∃ y : A.Domain, y.val = c x ∧ a.map y = x)
    (dv : d.val = δ) (pV : M.mem P.val V) (rV : M.mem R.val V)
    (O : Cond_order_d D P R P) (gen : Generic_d M P.val R.val P.val H)
    (gD : Generic_d D P R P (fun q => H q.val)) (hw : M.IsOmega w) (wd : M.mem w δ)
    {κ ν f : M.Domain} (oκ : M.IsOrdinal κ) (κT : M.mem κ T) (κν : M.mem κ ν)
    (νC : M.IsCardinal I ν) (wν : M.mem w ν) (fT : M.mem f T) (inj : M.IsSetInjectionFromTo I f P.val ν)
    {b : A.Domain} (ab : a.map b = ν) (stage : SetCoveredStage a b)
    (l : D.Domain → Born.Domain) (lg : ∀ x, Gval_d D P R P (fun q => H q.val) x (l x))
    (k : M.Domain → Outer.Domain) (kg : ∀ x, Gval_d M P.val R.val P.val H x (k x)) :
    let jt : D.Domain → A.Domain := fun x => ⟨j x.val,(Elementary.mem seed.el x.val T).mpr x.property⟩
    let G' := Em_generic_d jt (fun x => H x.val)
    let E := extension_l A ZA (jt P) (jt R) (jt P) G'
    ∃ _CE : E.Models ZFC, ∃ lift : Born.Domain → E.Domain, Elementary Born E lift ∧
      (∀ t x, Qval_d D P R P (fun q => H q.val) t x → Qval_d A (jt P) (jt R) (jt P) G' (jt t) (lift x)) ∧
      ∃ (r : FullMap E Outer) (u : E.Domain), SetCoveredStage r u ∧ r.map u = k κ ∧ E.mem u (lift (l d)) ∧
        (∀ t, M.mem t T → ∀ x, Qval_d M P.val R.val P.val H t x → ∃ y, r.map y = x) ∧
        (∀ t x, Qval_d A (jt P) (jt R) (jt P) G' t x →
          Qval_d M P.val R.val P.val H (a.map t) (r.map x)) ∧
        ∃ v : A.Domain → E.Domain, (∀ y, Gval_d A (jt P) (jt R) (jt P) G' y (v y)) ∧
          (∀ z, lift (l z) = v (jt z)) ∧ ∀ z, r.map (v z) = k (a.map z) := by
  intro jt G' E
  have tr := v_transitive_l I rank
  have jttr := v_transitive_l (kp_pair_l (ZF.modelsKP ZN))
    (Elementary.rank seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) rank)
  obtain ⟨ps,pow⟩ := ZF.exists_powerSet Z P.val
  have limδ := (UltimateL.Prelim.inaccessible CM sc).1.isLimitOrdinal
  have psV := v_power_mem_l I crit limδ pV pow
  obtain ⟨gt,lift,el,names,d₀,v,g₀,gv,square⟩ :=
    relativized_seed_small_stage_lift seed tr jttr nT nJ ZD ZA O
      (small_critical_member (CM := CM) hw wd sc pV crit) pow (tr _ vt _ psV)
      (small_critical_member (CM := CM) hw wd sc psV crit) gD
  have eqL z : l z = d₀ z := (lg z).unique_l O ZD gD (g₀ z)
  have sq z : lift (l z) = v (jt z) := (congrArg lift (eqL z)).trans (square z)
  have fix (x : D.Domain) (xv : M.mem x.val V) : a.map (jt x) = x.val := by
    obtain ⟨y,yc,ay⟩ := all x.val x.property
    have yx : y = jt x := Subtype.ext (yc.trans (cut.fixed seed sc crit vt xv))
    exact yx ▸ ay
  have ap := fix P pV
  have ar := fix R rV
  have eqG : G' = H ∘ a.map := realized_prefix_filter_push seed cut sc crit rank vt nT nJ a all pV
    (fun x hx => (gen.proper x hx).1)
  have pe : Pe_d jt := fun φ fc ρ =>
    ((elementary_actual_rank_restriction Z ZN seed.el nT nJ) φ fc ρ (image_env_l jt ρ) (fun _ => rfl)).symm
  have OA := em_order_l ZD.1 ZA.1 jt pe O
  obtain ⟨wₐ,wA⟩ := ZF.exists_omega ZA
  have aw := KP.kp_omega_image_eq_l (ZF.modelsKP ZA) (ZF.modelsKP Z) a.map a.inj a.full wA hw
  have cb := KP.kp_cardinal_reflect_l (ZF.modelsKP ZA) (ZF.modelsKP Z) a.map a.inj a.full
    (a := b) (ab.symm ▸ νC)
  have wAb : A.mem wₐ b := a.mem.mp (by rwa [aw,ab])
  have ib : A.IsInfiniteCardinal IA wₐ b :=
    ⟨cb,ZF.exists_inclusionInjection ZA IA (cb.1.transitive.memberSubset wAb)⟩
  obtain ⟨ff,_,af⟩ := all f fT
  have sm : A.CardinalLessOrEqual IA (jt P) b := by
    refine ⟨ff,(image_injection_iff CA Z a.map a.inj a.full).mpr ?_⟩
    simpa only [af,ap,ab] using inj
  obtain ⟨b₀,cκ,aκ⟩ := all κ κT
  have under : A.mem b₀ (jt d) := by
    change N.mem b₀.val (j d.val)
    rw [cκ,dv]
    exact cut.bound seed sc rank κT oκ
  have u_lt : E.mem (v b₀) (lift (l d)) := by
    rw [sq]
    obtain ⟨p,hp⟩ := gt.inhabited
    obtain ⟨m,ck,mf,mi⟩ := check_map_l OA ZA gt hp
    have same z := (gval_check_map_l OA ZA gt hp m ck z (v z)).mp (gv z)
    rw [← same b₀,← same (jt d)]
    exact (image_member_l m mi mf).mpr under
  have sz (y : M.Domain) (yt : M.mem y T) : ∃ x, a.map x = y := (all y yt).imp fun _ h => h.2
  obtain ⟨r,cov,ck,hit,forward⟩ := realized_named_prefix_equalities
    CM ZA a OA gen ap ar eqG rank lim sz stage wA ib sm v gv k kg
  have ckκ : r.map (v b₀) = k κ := (ck b₀).trans (congrArg k aκ)
  have ckν : r.map (v b) = k ν := (ck b).trans (congrArg k ab)
  have sub : Outer.MemberSubset (k κ) (k ν) := by
    obtain ⟨p,hp⟩ := gen.inhabited
    have oi : Cond_order_d M P.val R.val P.val := by
      let u : FullMap D M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun x y =>
        ⟨fun h => ⟨⟨y,tr _ x.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
      exact image_cond_order_l (ZF.modelsKP ZD) Z.1 u.map u.inj u.full O
    obtain ⟨j₀,jc,jf,ji⟩ := check_map_l oi Z gen hp
    have same : k = j₀ := funext fun x => ((gval_check_map_l oi Z gen hp j₀ jc x (k x)).mp (kg x)).symm
    rw [same]
    exact KP.kp_sub_image_l j₀ jf (νC.1.transitive.memberSubset κν)
  have covκ : SetCoveredStage r (v b₀) :=
    ⟨cov.setRange,fun y h => cov.cover y (fun z hz => ckν.symm ▸ sub z (ckκ ▸ h z hz))⟩
  refine ⟨preserves_zfc_l OA CA gt,lift,el,names,r,v b₀,covκ,ckκ,u_lt,?_,forward,v,gv,sq,ck⟩
  intro τ τT x tx
  obtain ⟨_,u,_,_,ux⟩ := hit τ τT x tx
  exact ⟨u,ux⟩

#print axioms realized_native_prefix_comparison
end UltimateL.Intro.WeakCollapse
