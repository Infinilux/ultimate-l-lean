import ColumnReadyBoundedObWitness
import UBRelativeEnumeration
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2300000

theorem vp_small_kpair_support {w κ D P y p : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (dt : M.TransitiveSet D) (ds : M.CardinalLessOrEqual I D κ)
    (pd : M.mem P D) (yd : M.mem y D) (pair : KPair_d M p P y) :
    ∃C,M.TransitiveSet C∧M.MemberSubset D C∧M.mem p C∧M.CardinalLessOrEqual I C κ := by
  obtain ⟨u,v,up,vp,uv⟩ := pair
  obtain ⟨B,bi⟩ := KP.exists_insert K D u
  obtain ⟨C,ci⟩ := KP.exists_insert K B v
  obtain ⟨E,ei⟩ := KP.exists_insert K C p
  have bt : M.TransitiveSet B := fun a ab b ba=>(bi b).mpr (.inl (((bi a).mp ab).elim
    (fun ad=>dt a ad b ba) (fun eq=>((up b).mp (eq ▸ ba)) ▸ pd)))
  have ct : M.TransitiveSet C := by
    intro a ac b ba
    apply (ci b).mpr;apply Or.inl
    rcases (ci a).mp ac with ab|eq
    · exact bt a ab b ba
    · exact (bi b).mpr (.inl (((vp b).mp (eq ▸ ba)).elim (fun eq=>eq ▸ pd) (fun eq=>eq ▸ yd)))
  have et : M.TransitiveSet E := by
    intro a ae b ba
    apply (ei b).mpr;apply Or.inl
    rcases (ei a).mp ae with ac|eq
    · exact ct a ac b ba
    · exact ((uv b).mp (eq ▸ ba)).elim
        (fun eq=>(ci b).mpr (.inl ((bi b).mpr (.inr eq))))
        (fun eq=>(ci b).mpr (.inr eq))
  exact ⟨E,et,fun a ad=>(ei a).mpr (.inl ((ci a).mpr (.inl ((bi a).mpr (.inl ad))))),
    (ei p).mpr (.inr rfl),ZF.infinite_insert_l I Z hw kc
      (ZF.infinite_insert_l I Z hw kc (ZF.infinite_insert_l I Z hw kc ds bi) ci) ei⟩

/-- Every κ-hereditary candidate belonging to L(P,y) has an actual
small Ready definability cell in V with one ordinal decoder. The
parameter is the literal Kuratowski pair (P,y). -/
theorem vp_bounded_relative_ob_witness {w κ l P y S p a C V : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (lc : M.IsCardinal I l) (kl : M.mem κ l) (wl : M.mem w l)
    (ps : M.MemberSubset P κ) (yf : Fn0_d w w y)
    (seed : Seed (M:=M) P y S) (pair : KPair_d M p P y) (ha : La_d S a)
    (ct : M.TransitiveSet C) (ac : M.mem a C) (sz : M.CardinalLessOrEqual I C κ)
    (vt : M.TransitiveSet V)
    (envelope : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B l→M.mem B V) :
    ∃B b q,M.mem B V∧M.mem b V∧M.mem q V∧M.TransitiveSet B∧
      Ja_d S b B∧(∀c,M.mem c b↔M.mem c B∧M.IsOrdinal c)∧
      (∃sb : M.mem S B,GhReadyAt (M:=M) S B sb)∧VpObIn B q p a := by
  let W := relativeModel Z S
  let ZW := la_model_zf_l S Z seed.transitive
  let K' := ZF.modelsKP ZW
  let J := kp_pair_l K'
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let p0 : W.Domain := ⟨P,seed.contains_left Z⟩
  let y0 : W.Domain := ⟨y,seed.contains_right Z⟩
  let s0 : W.Domain := ⟨S,la_seed_l S K₁⟩
  let w0 : W.Domain := ⟨w,la_ordinal_l S K₁ seed.transitive (hw.isOrdinal K)⟩
  have hw0 := la_omega_l S Z seed.transitive hw
  have WC := ordinal_real_relative_zfc Z hw (fun b hb=>kc.1.1.mem (ps b hb)) yf seed
  have so : ∀b,W.mem b p0→W.IsOrdinal b :=
    fun b hb=>(KP.kp_ord_image_l K' K e.map e.inj e.full).mpr (kc.1.1.mem (ps b.val hb))
  have yf0 := (rq_fn_image_l ZW Z e.map e.inj e.full w0 w0 y0).mpr yf
  obtain ⟨R,real⟩ := baire_exists_l J ZW hw0
  have yr := (real.2 y0).mpr (fn0_function_l K' yf0)
  obtain ⟨T,t⟩ := seed_exists ZW p0 y0
  have eq : T=s0 := Subtype.ext ((t.image Z ZW (la_inner_l Z seed.transitive)).unique Z seed)
  subst T
  obtain ⟨b,bp,ob⟩ := relative_degree_in_pair_hod ZW real yr so t
  have bmap : e.map b=p := kpair_unique_l M Z.1 (image_kpair_l e.map e.full bp) pair
  have hp : La_d S p := bmap ▸ b.property
  have bval : b=(⟨p,hp⟩ : W.Domain) := Subtype.ext bmap
  have od := ob (⟨a,ha⟩ : W.Domain) (la_model_all_l Z seed.transitive _)
  have ob' := bval ▸ od
  obtain ⟨D,dt,sd,ad,ds⟩ := vp_small_seed_and_object_support Z hw kc ps yf seed ct ac sz
  obtain ⟨u,up,tc⟩ := seed
  have pd : M.mem P D := dt S sd P (tc.1 u tc.2.1 P ((up P).mpr (.inl rfl)))
  have yd : M.mem y D := dt S sd y (tc.1 u tc.2.1 y ((up y).mpr (.inr rfl)))
  obtain ⟨E,et,sub,ep,es⟩ := vp_small_kpair_support Z hw kc dt ds pd yd pair
  exact vp_bounded_ob_witness Z hw kc lc kl wl tc.1 WC hp ha ob' et (sub S sd) ep (sub a ad) es vt envelope

#print axioms vp_bounded_relative_ob_witness
end UltimateL.RouteCol

