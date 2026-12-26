import ColumnReadySmallObUnique
import ColumnReadyCardinalInflation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2300000
attribute [local irreducible] vp_ob_base_m vp_ob_body_m vp_ob_test_m

/-- A parameter-OD candidate in the genuine relative model has an
ordinal-coded defining cell in the uniform old small-carrier envelope.
The decoder is LOCAL to that explicit Ready cell, and includes its
uniqueness statement. -/
theorem vp_bounded_ob_witness {w κ l S p a C V : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (lc : M.IsCardinal I l) (kl : M.mem κ l) (wl : M.mem w l)
    (st : M.TransitiveSet S) (WC : (relativeModel Z S).Models ZFC)
    (hp : La_d S p) (ha : La_d S a)
    (ob : Ob_d (M:=relativeModel Z S) (⟨p,hp⟩ : (relativeModel Z S).Domain)
      (⟨a,ha⟩ : (relativeModel Z S).Domain))
    (ct : M.TransitiveSet C) (sc : M.mem S C) (pc : M.mem p C) (ac : M.mem a C)
    (size : M.CardinalLessOrEqual I C κ)
    (vt : M.TransitiveSet V)
    (envelope : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B l→M.mem B V) :
    ∃B b q,M.mem B V∧M.mem b V∧M.mem q V∧M.TransitiveSet B∧
      Ja_d S b B∧(∀c,M.mem c b↔M.mem c B∧M.IsOrdinal c)∧
      (∃sb : M.mem S B,GhReadyAt (M:=M) S B sb)∧VpObIn B q p a := by
  let W := relativeModel Z S
  let ZW := la_model_zf_l S Z st
  let K' := ZF.modelsKP ZW
  let J := kp_pair_l K'
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z st).inj,(la_inner_l Z st).full⟩
  let s : W.Domain := ⟨S,la_seed_l S K₁⟩
  let x : W.Domain := ⟨a,ha⟩
  let p' : W.Domain := ⟨p,hp⟩
  let l' : W.Domain := ⟨l,la_ordinal_l S K₁ st lc.1⟩
  let w' : W.Domain := ⟨w,la_ordinal_l S K₁ st (hw.isOrdinal K)⟩
  have hw' := la_omega_l S Z st hw
  have lc' := vp_cardinal_down Z WC e (l:=l') lc
  have wl' : W.mem w' l' := wl
  have inf : W.IsInfiniteCardinal J w' l' :=
    ⟨lc',ZF.exists_inclusionInjection ZW J (lc'.1.transitive.memberSubset wl')⟩
  obtain ⟨A,pair⟩ := KP.exists_pair K' s p'
  obtain ⟨A',pair'⟩ := KP.exists_pair K' A x
  obtain ⟨D,tc⟩ := ZF.tc_exists_l J ZW A'
  have tcup := Tc_d.image_l (ZF.models_kpi_l ZW) K₁ e.map e.inj e.full tc
  have pairup := image_pair_l e.map e.full pair
  have pairup' := image_pair_l e.map e.full pair'
  obtain ⟨Y,insert⟩ := KP.exists_insert K C (e.map A)
  obtain ⟨Y',insert'⟩ := KP.exists_insert K Y (e.map A')
  have yt : M.TransitiveSet Y := by
    intro u uy v vu
    apply (insert v).mpr;apply Or.inl
    rcases (insert u).mp uy with uc|eq
    · exact ct u uc v vu
    · exact ((pairup v).mp (eq ▸ vu)).elim (fun eq=>eq ▸ sc) (fun eq=>eq ▸ pc)
  have yt' : M.TransitiveSet Y' := by
    intro u uy v vu
    apply (insert' v).mpr;apply Or.inl
    rcases (insert' u).mp uy with uc|eq
    · exact yt u uc v vu
    · exact ((pairup' v).mp (eq ▸ vu)).elim
        (fun eq=>(insert v).mpr (.inr eq)) (fun eq=>(insert v).mpr (.inl (eq ▸ ac)))
  have ys := ZF.infinite_insert_l I Z hw kc size insert
  have ys' := ZF.infinite_insert_l I Z hw kc ys insert'
  have dy := tcup.2.2 Y' yt' ((insert' (e.map A')).mpr (.inr rfl))
  obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I dy
  obtain ⟨k,ki⟩ := ys'
  have dsize := ZF.exists_compositionInjection Z I ji ki
  have dsmall := vp_small_cardinal_inflation Z WC e (l:=l') (C:=D) lc kl dsize
  have aD := tc.1 A' tc.2.1 A ((pair' A).mpr (.inl rfl))
  have sd := tc.1 A aD s ((pair s).mpr (.inl rfl))
  have pd := tc.1 A aD p' ((pair p').mpr (.inr rfl))
  have xd := tc.1 A' tc.2.1 x ((pair' x).mpr (.inr rfl))
  have sT : W.TransitiveSet s := fun u us v vu=>st u.val us v.val vu
  obtain ⟨B,q,bt,small,sb,pb,ab,qb,rd,truth⟩ :=
    vp_small_ob_ready_hull WC hw' inf sT (la_model_all_l Z st) tc.1 sd pd xd dsmall ob
  have localob : VpObIn B q p' x := by
    refine vp_ob_in_iff.mpr ⟨bt,qb,pb,ab,?_⟩
    let σ : Env (rt_model_l B ⟨⟨q,qb⟩⟩) 3 :=
      ⟨fun i=>[⟨q,qb⟩,⟨p',pb⟩,⟨x,ab⟩].get i,fun _=>⟨s,sb⟩⟩
    let τ : Env (rt_model_l B ⟨⟨q,qb⟩⟩) 3 :=
      ⟨fun i=>[⟨q,qb⟩,⟨p',pb⟩,⟨x,ab⟩].get i,fun _=>⟨q,qb⟩⟩
    exact (Formula.closed_env_l vp_ob_test_m vp_ob_test_closed (ρ:=σ) (η:=τ) rfl).mp truth
  let ρ : Env W 4 := ⟨fun i=>[B,q,p',x].get i,fun _=>B⟩
  have upob := (delta0_image_l e.map e.inj e.full (vp_ob_in_delta (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)) ρ).mp localob
  have obV : VpObIn (e.map B) (e.map q) p a := by
    have envEq : image_env_l e.map ρ = (⟨fun i=>[e.map B,e.map q,p,a].get i,fun _=>e.map B⟩ : Env M 4) := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))))),rfl⟩
    rw [envEq] at upob
    exact upob
  obtain ⟨hh,hf⟩ := small
  have smallup := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full hf
  have tB := image_transitive_l e.map e.full bt
  have bu := envelope (e.map B) tB ⟨e.map hh,smallup⟩
  have rdu := gh_ready_at_full_image Z ZW e bt sb rd
  obtain ⟨b,lim,lev,height,_⟩ := gh_ready_limit Z tB (e.mem.mpr sb) rdu
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (fun c cb=>((height c).mp cb).1)
  have bsmall := ZF.exists_compositionInjection Z I ii smallup
  have bv := envelope b lim.1.transitive bsmall
  have qv := vt (e.map B) bu (e.map q) (e.mem.mpr qb)
  exact ⟨e.map B,b,e.map q,bu,bv,qv,tB,lev,height,⟨e.mem.mpr sb,rdu⟩,obV⟩

#print axioms vp_bounded_ob_witness
end UltimateL.RouteCol

