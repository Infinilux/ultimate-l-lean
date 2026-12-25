import UltimateL_WoodinIssue30ValueRead
/-!
# Steel 6.5: exact reals of genuine ZFC forcing extensions

The two heights u<t separate the forcing from the ZFC background. For
any t above u the same check table is read in the full generic extension.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)

open UltimateL.Sealing
variable (hw : M.IsOmega w) (q : OnStages Φ)
  (t u : s.stages.Stage) (ut : D.left.mem u.height t.height)

def ambient : FullMap (s.localGround hw q t) M :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h,rt_model_full_l (s.transitive_level t) (s.has_level hw q t)⟩

def levelOmega : (s.localGround hw q t).Domain := ⟨w,s.has_w hw q t⟩

def FromExtension (x : M.Domain) : Prop :=
  ∃ (u t : s.stages.Stage) (ut : D.left.mem u.height t.height),
    let L := s.localGround hw q t
    let Q := s.localTower hw q t u ut
    let G := s.localFilter hw q t u
    ∃ S, Cond_order_d L Q S Q ∧ Generic_d L Q S Q G ∧
      (∀ a c, Entry_d L a c S ↔ M.mem a.val u.Q.val ∧ M.mem c.val u.Q.val ∧
        Entry_d D.left ((s.levelMap hw q t).map a) ((s.levelMap hw q t).map c) u.R) ∧
      ∃ τ, Name_d L Q τ ∧ Fn_value_d (ZFC.models_zf_l (s.level_zfc hw q t))
        (s.ambient hw q t).map Q S Q (s.levelOmega hw q t) τ G x

theorem reduce_table (S : (s.localGround hw q t).Domain)
    (O : Cond_order_d (s.localGround hw q t) (s.localTower hw q t u ut) S (s.localTower hw q t u ut))
    (g : Generic_d (s.localGround hw q t) (s.localTower hw q t u ut) S (s.localTower hw q t u ut)
      (s.localFilter hw q t u))
    (A : D.left.Domain) (prod : D.left.IsCartesianProduct (kp_pair_l s.native) A D.wLeft D.wLeft)
    (x : M.Domain) (real : Fn0_d (M:=M) w w x) :
    Table D.groundMap A (s.lowFilter u) x ↔
    ∃ τ, Name_d (s.localGround hw q t) (s.localTower hw q t u ut) τ ∧
      Fn_value_d (ZFC.models_zf_l (s.level_zfc hw q t)) (s.ambient hw q t).map
        (s.localTower hw q t u ut) S (s.localTower hw q t u ut) (s.levelOmega hw q t)
        τ (s.localFilter hw q t u) x := by
  let e := s.levelMap hw q t
  let z := ZFC.models_zf_l (s.level_zfc hw q t)
  let n := s.levelOmega hw q t
  obtainₛ J, sq := ⟪n × n⟫ using (kp_pair_l (ZF.modelsKP z))
  have big := image_product_l (hEN:=s.native.1) (hPN:=KP.exists_pair s.native)
    e.map e.inj e.full sq
  have eq : e.map J = A := product_unique s.native big prod
  subst A
  have cut := Table.restrict (e:=D.groundMap) (i:=s.ambient hw q t)
    (s.level_zfc hw q t) s.native (s.level_rich hw q t) (fun _ => rfl)
    (G:=s.lowFilter u) J (s.localTower hw q t u ut) (fun _ h => h.2) x
  exact cut.trans (Table.fn_value k z (s.ambient hw q t) sq O g real)

theorem by_extension (x : M.Domain) (real : Fn0_d (M:=M) w w x) :
    s.ByTable x ↔ s.FromExtension hw q x := by
  constructor
  · rintro ⟨u,A,prod,read⟩
    obtain ⟨t,ut⟩ := s.later u
    obtain ⟨S,O,g,ord⟩ := s.local_generic hw q t u ut
    exact ⟨u,t,ut,S,O,g,ord,(s.reduce_table hw q t u ut S O g A prod x real).mp read⟩
  · rintro ⟨u,t,ut,S,O,g,_,read⟩
    let n := s.levelOmega hw q t
    let z := ZFC.models_zf_l (s.level_zfc hw q t)
    obtainₛ J, sq := ⟪n × n⟫ using (kp_pair_l (ZF.modelsKP z))
    let e := s.levelMap hw q t
    have big := image_product_l (hEN:=s.native.1) (hPN:=KP.exists_pair s.native)
      e.map e.inj e.full sq
    exact ⟨u,e.map J,big,(s.reduce_table hw q t u ut S O g (e.map J) big x real).mpr read⟩

end SmallFactor

theorem actual_tower_reals (C : M.Models ZFC) (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (wl : M.mem w Λ) (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (cof : Unbounded C Λ) (ψ : Rt_form_m 4) :
    ∃ R : List Request, ∀ (pack : M.Domain) (extra : List Lr_formula),
      let F := reflectList R (towerQuestions ++ (realQuestions ++ (tableQ :: extra)))
      ∃ θ H χ L B X Y, Prepared C w Λ V θ H b χ L B X ∧ M.mem pack X ∧
        Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧
        Image C w Λ H X Y ∧ ∃ (D : Collapses C w X Y F) (s : SmallFactor D Λ V b R ψ)
          (Q : D.right.Domain) (qs : OnStages F), Formula.satisfies
            (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m ∧
          ∀ z, M.mem z Q.val ↔ Fn0_d (M:=M) w w z ∧ s.FromExtension hw qs z := by
  obtain ⟨R,build⟩ := bounded_reals C hw lim wl rank cond cof ψ
  refine ⟨R,?_⟩
  intro pack extra F
  obtain ⟨θ,H,χ,L,B,X,Y,p,px,ey,small,sub,im,D,s,Q,act,mem⟩ := build pack (tableQ :: extra)
  have qt : ∀ q ∈ towerQuestions, q ∈ F :=
    fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))))
  have qs : OnStages F := fun q h => qt q (List.mem_append.mpr (.inr h))
  have test : tableQ ∈ F := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (List.mem_cons_self ..))))))))
  refine ⟨θ,H,χ,L,B,X,Y,p,px,ey,small,sub,im,D,s,Q,qs,act,?_⟩
  intro z
  exact (mem z).trans (and_congr_right fun real =>
    (s.table_iff test z).trans (s.by_extension hw qs z real))

#print axioms actual_tower_reals
#print axioms SmallFactor.reduce_table
#print axioms SmallFactor.by_extension
end UltimateL.Intro.WeakCollapse.Steel66
