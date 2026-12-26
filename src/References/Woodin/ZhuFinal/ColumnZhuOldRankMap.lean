import ColumnZhuEvalCountedMembers
import YesMetaZFC.SetTheory.Collapse.Uniqueness

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 3000000

set_predicate ZhuOldMap / zhu_old_map_m (t B F) in M satisfies zhu_old_map_read :=
  ⟪(∀ x ∈ B,∀ y ∈ x,y ∈ B) ∧ fn0_sat_l(t,B,F) ∧
    (∀ y ∈ B,∃ x ∈ t,rd_entry0_sat_l(x,y,F)) ∧
    (∀ x ∈ t,∀ y ∈ t,∀ a ∈ B,∀ b ∈ B,
      rd_entry0_sat_l(x,a,F) ∧ rd_entry0_sat_l(y,b,F) → (x ∈ y ↔ a ∈ b))⟫

theorem zhu_old_map_delta {n} (t B F : Term n) : (zhu_old_map_m t B F).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem ..))) (.conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) (.iff (.mem ..) (.mem ..)))))))))

theorem zhu_old_map_iff {t B F : M.Domain} :
    ZhuOldMap t B F↔M.TransitiveSet B∧Mc_map_d t B F := by
  constructor
  · rintro ⟨tr,fn,onto,mem⟩
    exact ⟨tr,fn,fun y hy=>(onto y hy).imp fun _ h=>h.2,fun x y a b xa yb=>mem x (fn.bound_l xa).1 y (fn.bound_l yb).1 a (fn.bound_l xa).2 b (fn.bound_l yb).2 ⟨xa,yb⟩⟩
  · rintro ⟨tr,mc⟩
    exact ⟨tr,mc.function,fun y hy=>(mc.onto y hy).imp fun x xy=>⟨(mc.function.bound_l xy).1,xy⟩,fun x _ y _ a _ b _ h=>mc.member x y a b h.1 h.2⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM

/-- The original hull collapse restricted to its actual lower support
trace is a genuine transitive collapse onto the literal old rank. -/
theorem zhu_old_rank_map
    {X V t W0 F0 B : M.Domain}
    (tr : M.TransitiveSet V) (vt : Sp_inter_d V X t)
    (wi : Mc_iso_d X W0 F0) (bt : M.TransitiveSet W0)
    (edge : Rd_entry_d V B F0) :
    ∃ F,ZhuOldMap t B F∧(∀ x y,Rd_entry_d x y F↔M.mem x t∧Rd_entry_d x y F0) := by
  obtainₛ F,fr := ⟪p ∈ F0 | ∃ x ∈ t,∃ y ∈ B,kpair0_sat_l(p,x,y)⟫
  have yy x y (xt : M.mem x t) (xy : Rd_entry_d x y F0) : M.mem y B :=
    (wi.member x V y B xy edge).mp ((vt x).mp xt).2
  have read x y : Rd_entry_d x y F↔M.mem x t∧Rd_entry_d x y F0 := by
    constructor
    · rintro ⟨p,pp,pf⟩
      obtain ⟨pF,u,ut,v,vB,pp'⟩ := (fr p).mp pf
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pp pp'
      exact ⟨ut,p,pp,pF⟩
    · rintro ⟨xt,⟨p,pp,pF⟩⟩
      exact ⟨p,pp,(fr p).mpr ⟨pF,x,xt,y,yy x y xt ⟨p,pp,pF⟩,pp⟩⟩
  have fn : Fn0_d t B F := by
    refine ⟨fun p pf=>((fr p).mp pf).2,?_,?_⟩
    · intro x xt
      obtain ⟨y,_,xy⟩ := wi.function.2.1 x ((vt x).mp xt).1
      exact ⟨y,yy x y xt xy,(read x y).mpr ⟨xt,xy⟩⟩
    · intro x xt y yB z zB xy xz
      exact wi.function.2.2 x ((vt x).mp xt).1 y (wi.function.bound_l ((read x y).mp xy).2).2
        z (wi.function.bound_l ((read x z).mp xz).2).2 ((read x y).mp xy).2 ((read x z).mp xz).2
  have onto y (yB : M.mem y B) : ∃ x,M.mem x t∧Rd_entry_d x y F := by
    obtain ⟨x,xy⟩ := wi.onto y (bt B (wi.function.bound_l edge).2 y yB)
    have xt := (vt x).mpr ⟨(wi.function.bound_l xy).1,(wi.member x V y B xy edge).mpr yB⟩
    exact ⟨x,xt,(read x y).mpr ⟨xt,xy⟩⟩
  have trB : M.TransitiveSet B := by
    intro y yB z zy
    obtain ⟨x,xt,xy⟩ := onto y yB
    obtain ⟨a,az⟩ := wi.onto z (bt y (bt B (wi.function.bound_l edge).2 y yB) z zy)
    exact (wi.member a V z B az edge).mp
      (tr x ((vt x).mp xt).2 a ((wi.member a x z y az ((read x y).mp xy).2).mpr zy))
  exact ⟨F,zhu_old_map_iff.mpr ⟨trB,fn,fun y hy=> (onto y hy).imp fun _ h=>h.2,
    fun x y a b xa yb=>wi.member x y a b ((read x a).mp xa).2 ((read y b).mp yb).2⟩,read⟩

theorem zhu_counted_transitive_h {w χ H B : M.Domain}
    (hw : M.IsOmega w) (above : M.mem w χ) (hH : H_d I χ H)
    (tr : M.TransitiveSet B) (count : M.CardinalLessOrEqual I B w) : M.mem B H := by
  obtain ⟨C,cr⟩ := KP.exists_insert (ZF.modelsKP Z) B B
  have ct : M.TransitiveSet C := by
    intro x xc y yx
    exact (cr y).mpr (.inl (((cr x).mp xc).elim (fun xb=>tr x xb y yx) (fun h=>h ▸ yx)))
  exact (hH B).mpr (ZF.hmem_of_transitive_l I Z ct ((cr B).mpr (.inr rfl)) above
    (ZF.countable_insert_l I Z hw count cr))

/-- An actual transitive collapse of a counted lower trace can be read
inside the same evaluated Hχ. Uniqueness identifies the actual old
rank and graph; no high rank from an arbitrary pseudo-model is used. -/
theorem zhu_eval_old_map
    {w χ H E t B F : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (hn : Nonempty {x // M.mem x H}) (EH : M.MemberSubset E H)
    (wit : ZhuFiniteWitness E H hn)
    (tE : M.mem t E) (count : M.CardinalLessOrEqual I t w) (map : ZhuOldMap t B F) :
    M.mem B E∧M.mem F E∧M.CardinalLessOrEqual I B w := by
  obtain ⟨trB,mc⟩ := zhu_old_map_iff.mp map
  have countB := ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) count
    (fn0_function_l (ZF.modelsKP Z) mc.function)
    (fun y hy=> (mc.onto y hy).imp fun x xy=>⟨(mc.function.bound_l xy).1,xy⟩)
  have BH := zhu_counted_transitive_h CM hw above hH trB countB
  have FH := ZFC.h_relation_l CM hw reg above hH (EH _ tE) BH mc.function.1
  let N := rt_model_l H hn
  let tN : N.Domain := ⟨t,EH _ tE⟩
  let ρ : Env N 1 := ⟨fun _=>tN,fun _=>tN⟩
  let φ : UnarySchema 1 := {code := closedₛ .existsE (zhu_old_map_m (.bound 2) (.bound 1) .newest)}
  have subread (b f : N.Domain) :
      Formula.satisfies ((ρ.push b).push f) (zhu_old_map_m (.bound 2) (.bound 1) .newest) ↔
      ZhuOldMap t b.val f.val := by
    rw [rt_model_delta_l (ZF.h_transitive_l I Z hH) hn (zhu_old_map_delta ..)]
    exact zhu_old_map_read Z.1 ..
  have read b : φ.denote ρ b ↔ ∃ f : N.Domain,ZhuOldMap t b.val f.val := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,subread]
  obtain ⟨b,bE,bb⟩ := wit 0 φ ρ (fun _=>tE)
    ⟨⟨B,BH⟩,(read _).mpr ⟨⟨F,FH⟩,map⟩⟩
  let η : Env N 2 := ⟨fun i=>[tN,b].get i,fun _=>tN⟩
  let ψ : UnarySchema 2 := {code := closedₛ zhu_old_map_m (.bound 1) (.bound 2) .newest}
  have rr f : ψ.denote η f↔ZhuOldMap t b.val f.val := by
    simp only [ψ,schema_eval]
    rw [rt_model_delta_l (ZF.h_transitive_l I Z hH) hn (zhu_old_map_delta ..)]
    exact zhu_old_map_read Z.1 ..
  obtain ⟨f,fE,ff⟩ := wit 1 ψ η (Fin.cases tE (Fin.cases bE (fun i=>Fin.elim0 i)))
    (by obtain ⟨f,ff⟩:=(read b).mp bb;exact ⟨f,(rr f).mpr ff⟩)
  obtain ⟨trb,mcb⟩ := zhu_old_map_iff.mp ((rr f).mp ff)
  obtain ⟨be,fe⟩ := mc_map_unique_l (ZF.models_kpi_l Z) mcb mc trb trB
  exact ⟨be ▸ bE,fe ▸ fE,countB⟩

#print axioms zhu_old_rank_map
#print axioms zhu_eval_old_map
end UltimateL.RouteCol
