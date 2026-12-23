import UltimateL_WoodinGHOrdinalRealPosition

/-! The very same standard ordinal-position test drifts between nested
actual HC carriers under a thin indexed gap. Its ordinal parameter is
fixed for every challenge, including when an original OD code is large. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private def indexEnv {N : Structure.{0}} (i x : N.Domain) : Env N 2 :=
  ⟨Fin.cases x (fun _ => i),fun _ => i⟩

noncomputable def ghOrdinalOnly : Formula 1 2 :=
  .forallE (.iff (ghOrdinalRead.rename (Fin.cases 0 (fun _ => 2)))
    (Formula.extensionalEq .newest (.bound 1)))

theorem gh_ordinal_only_closed : ghOrdinalOnly.FreeClosed :=
  ⟨(Definitional.Formula.freeClosed_rename ..).mpr gh_ordinal_read_closed,
    (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩

private theorem only_iff {N : Structure.{0}} (ext : Extensional N) (i x : N.Domain) :
    Formula.satisfies (indexEnv i x) ghOrdinalOnly ↔
      ∀ y, Formula.satisfies (indexEnv i y) ghOrdinalRead ↔ y = x := by
  simp only [ghOrdinalOnly,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_extensionalEq_iff_eq ext, Formula.satisfies_rename]
  have eq (y : N.Domain) :
      Env.reindex ((indexEnv i x).push y) (Fin.cases 0 (fun _ => 2)) = indexEnv i y := by
    change (⟨_,_⟩ : Env N 2) = ⟨_,_⟩
    apply congrArg (fun b => (⟨b, fun _ => i⟩ : Env N 2))
    exact funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))
  simp only [eq]
  rfl

variable {w R x i y B θ I f g : M.Domain}
include Z in
private theorem actual_iff (tb : M.TransitiveSet B) (ib : M.mem i B) (xb : M.mem x B) :
    GhMovePoint (M:=M) ghOrdinalOnly B i x ↔
      ∀ z, M.mem z B → (GhMovePoint (M:=M) ghOrdinalRead B i z ↔ z = x) := by
  let ne : Nonempty {z // M.mem z B} := ⟨⟨x,xb⟩⟩
  let e := rt_model_ext_l Z.1 tb ne
  let ci : (rt_model_l B ne).Domain := ⟨i,ib⟩
  let cx : (rt_model_l B ne).Domain := ⟨x,xb⟩
  constructor
  · rintro ⟨_,_,ok⟩ z zb
    have r := (only_iff e ci cx).mp ok ⟨z,zb⟩
    exact ⟨fun ⟨_,_,sat⟩ => congrArg Subtype.val (r.mp sat),
      fun eq => ⟨ib,zb,r.mpr (Subtype.ext eq)⟩⟩
  intro all
  refine ⟨ib,xb,(only_iff e ci cx).mpr fun z => ?_⟩
  exact ⟨fun hit => Subtype.ext ((all _ z.property).mp ⟨ib,z.property,hit⟩),
    fun eq => ((all _ z.property).mpr (congrArg Subtype.val eq)).choose_spec.choose_spec⟩

variable (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include gap wide in
set_option maxHeartbeats 2800000 in
theorem gh_ordinal_nested_drift :
    ∃ i B, M.IsOrdinal i ∧ Kh_counted_d w i ∧ Kh_counted_d w B ∧ M.TransitiveSet B ∧
      GhMovePoint (M:=M) ghOrdinalOnly B i x ∧ GhMovePoint (M:=M) ghOrdinalRead B i x ∧
      ∀ D, M.CardinalLessOrEqual J D w → ∃ y, M.mem y R ∧ ¬M.mem y D ∧ ¬Od_d y ∧
        ∀ a, Kh_counted_d w a → ∃ C, Kh_counted_d w C ∧ M.TransitiveSet C ∧
          M.mem a C ∧ M.mem B C ∧ M.MemberSubset B C ∧
          GhMovePoint (M:=M) ghOrdinalOnly C i y ∧
          GhMovePoint (M:=M) ghOrdinalRead C i y ∧ ¬ GhMovePoint (M:=M) ghOrdinalRead C i x := by
  obtain ⟨i,oi,si,pos⟩ := gh_ordinal_real_position Z gap.real gap.ad gap.dc gap.xr gap.od
  have ih := gh_counted_subset Z gap.real.1 oi.transitive si (fun _ => id)
  have xh := (gh_counted_omega_reals Z gap.real.1).2 x
    (fn0_of_function_l K ((gap.real.2 x).mp gap.xr))
  have yes : Formula.satisfies (indexEnv i x) ghOrdinalOnly :=
    (only_iff Z.1 i x).mpr fun y => (ghOrdinalReal_sat_l Z Z.1 (indexEnv i y) (.bound 1) .newest).trans (pos y)
  obtain ⟨H,space⟩ := gh_hc_exists Z gap.dc gap.real
  obtain ⟨α,T,rank,_,ht,ref⟩ := ZF.lr_reflect_l J Z ghOrdinalOnly gh_ordinal_only_closed H
  have tt := v_transitive_l J rank
  have inside (z) (zh : Kh_counted_d w z) := tt H ht z ((space z).mpr zh)
  have it := inside i ih
  have xt := inside x xh
  let ne : Nonempty {z // M.mem z T} := ⟨⟨x,xt⟩⟩
  let ci : (rt_model_l T ne).Domain := ⟨i,it⟩
  let cx : (rt_model_l T ne).Domain := ⟨x,xt⟩
  have refyes := (ref (indexEnv i x) (Fin.cases xt (Fin.cases it (fun j => j.elim0)))).mp yes
  have tp : GhMovePoint (M:=M) ghOrdinalOnly T i x := ⟨it,xt,
    (sc_relative_sat_l tt ne ghOrdinalOnly gh_ordinal_only_closed (indexEnv ci cx) ((indexEnv i x).push T)
      .newest (fun j => .bound j.succ) rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))).mp refyes⟩
  have good := gh_rich_lift Z gap.real.1 gap.dc ghOrdinalOnly gh_ordinal_only_closed true tt inside
    xh ih oi (show GhRichParam (M:=M) true w i i from rfl) tp
  obtain ⟨B,bh,tb,_,_,r,_,mark,pb⟩ := good i ih
  change r = i at mark
  subst r
  have one := (actual_iff Z tb pb.choose pb.choose_spec.choose).mp pb
  refine ⟨i,B,oi,ih,bh,tb,pb,(one x pb.choose_spec.choose).mpr rfl,?_⟩
  intro D ds
  obtain ⟨y,yr,out,non,prof⟩ := gh_path_rich Z gap wide ghOrdinalOnly gh_ordinal_only_closed oi tt inside tp D ds
  refine ⟨y,yr,out,non,fun a ah => ?_⟩
  obtain ⟨P,ph,pack⟩ := gh_hc_family Z gap.real.1 (fun j : Fin 2 => [a,B].get j)
    (Fin.cases ah (Fin.cases bh (fun j => j.elim0)))
  obtain ⟨C,r,ch,tc,pc,_,_,_,same,_,py⟩ := prof P ph
  obtain rfl := same ih
  have bc := tc P pc B (pack 1)
  have inc := tc B bc
  have truth := (actual_iff Z tc py.choose py.choose_spec.choose).mp py
  exact ⟨C,ch,tc,tc P pc a (pack 0),bc,inc,py,(truth y py.choose_spec.choose).mpr rfl,
    fun hit => non (((truth x (inc x pb.choose_spec.choose)).mp hit) ▸ gap.od)⟩

#print axioms gh_ordinal_nested_drift
end UltimateL.Intro.RankMarker
