import ColumnZhuPositiveNat
namespace UltimateL.RouteCol
open UltimateL.Intro UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))
variable (card:M.IsInfiniteCardinal J w κ)
  (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→GhOrdinaryProjection Z w κ B)

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : ∀x i j,Rd_entry_d (M:=M) x i F→Rd_entry_d x j F→i=j)
    (eval : GhResponseTest Z w R θ P)


variable (cmp : ZhuPosBinaryTest Z w R κ (GhRankLt (M:=M) η F))
variable (dom : ∀ {a:M.Domain→M.Domain},GhRealName (M:=M) w a→ZhuSuslinPC Z w R κ (fun x=>∃i,M.mem i η∧Rd_entry_d (a x) i F))
variable {δ₀ : M.Domain→M.Domain} (out : ∀ x,Fn0_d w w x→Rd_entry_d z (δ₀ x) x)
variable (base : ZhuPosBinaryTest Z w R κ (fun u v=>Rd_entry_d u v D)) (edge : ZhuPosBinaryTest Z w R κ (fun u v=>Rd_entry_d u v E))
variable (onto : ∀ i,M.mem i η→∃x,M.mem x R∧Rd_entry_d x i F)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
include real ad dc th coord spl top card cover in
theorem zpc_tagged (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (a : M.Domain) : ZhuSuslinPC Z w R κ (fun x => GhSplit Z w (α x) a (β x)) := by
  apply zpc_congr Z (zpc_and Z real card
    (zpc_from_pc Z real ad dc th cover (gh_pc_const Z real ad dc th top (gh_real_comp Z real coord.1 na) a))
    (zpc_from_pc Z real ad dc th cover (gh_pc_eq Z real ad dc th top (gh_real_comp Z real coord.2.1 na) nb)))
  intro x xf
  have h := spl _ (na.2.2 x xf)
  change l (α x) = a ∧ r (α x) = β x ↔ _
  exact ⟨fun e => by rw [← e.1,← e.2]; exact h,fun k => gh_split_eq Z real.1 h k⟩

include real ad dc th coord spl top card cover in
theorem zpc_emit (a : M.Domain) : ZhuPosBinaryTest Z w R κ (GhEmit Z w R a) := by
  intro α β na nb
  refine zpc_ex Z real card coord (body := fun x q => GhTagPair Z w R a (α x) (β x) q) ?_
  exact zpc_from_pc Z real ad dc th cover (gh_pc_tag Z real ad dc th coord spl top (gh_real_comp Z real na coord.1)
    (gh_real_comp Z real nb coord.1) coord.2.1 a)

include real ad dc th coord spl top card cover in
theorem zpc_expand (a : M.Domain) :
    ZhuPosBinaryTest Z w R κ (fun p q => ∃ y, M.mem y R ∧ GhTagPair Z w R a p y q) := by
  intro α β na nb
  refine zpc_ex Z real card coord (body := fun x y => GhTagPair Z w R a (α x) y (β x)) ?_
  exact zpc_from_pc Z real ad dc th cover (gh_pc_tag Z real ad dc th coord spl top (gh_real_comp Z real na coord.1)
    coord.2.1 (gh_real_comp Z real nb coord.1) a)

include real ad dc th coord spl top eval card cover in
theorem zpc_collect (b : M.Domain) : ZhuPosBinaryTest Z w R κ
    (fun p q => ∃ c, M.mem c R ∧ GhSplit Z w p b c ∧
      ∃ u, M.mem u R ∧ GhRun (M := M) P c u q) := by
  intro α β na nb
  refine zpc_ex Z real card coord (body := fun x c => GhSplit Z w (α x) b c ∧
    ∃ u, M.mem u R ∧ GhRun (M := M) P c u (β x)) ?_
  refine zpc_and Z real card
    (zpc_tagged Z real ad dc th coord spl top card cover (gh_real_comp Z real na coord.1) coord.2.1 b) ?_
  refine zpc_ex Z real card coord (body := fun y u => GhRun (M := M) P (r y) u (β (l y))) ?_
  exact zpc_from_pc Z real ad dc th cover (eval (gh_real_comp Z real coord.2.1 coord.1) coord.2.1
    (gh_real_comp Z real nb (gh_real_comp Z real coord.1 coord.1)))

include real ad dc th coord spl top eval card cover in
theorem zpc_call (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) (t : M.Domain) :
    ZhuSuslinPC Z w R κ (fun x => GhCall Z w R P t (α x) (β x) (γ x)) := by
  refine zpc_ex Z real card coord (body := fun x u => GhTagPair Z w R t u (α x) (β x) ∧
    GhRun (M := M) P (α x) u (γ x)) ?_
  have c := gh_real_comp Z real na coord.1
  exact zpc_and Z real card
    (zpc_from_pc Z real ad dc th cover (gh_pc_tag Z real ad dc th coord spl top coord.2.1 c (gh_real_comp Z real nb coord.1) t))
    (zpc_from_pc Z real ad dc th cover (eval c coord.2.1 (gh_real_comp Z real ng coord.1)))


include real ad dc th coord spl top eval cmp card cover in
theorem zpc_before (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) (t : M.Domain) :
    ZhuSuslinPC Z w R κ (fun x => GhInstructionPrior Z w R η F P t (α x) (β x) (γ x)) := by
  refine zpc_ex Z real card coord (body := fun x v => GhRankLt (M := M) η F v (β x) ∧
    GhCall Z w R P t (α x) v (γ x)) ?_
  exact zpc_and Z real card
    (cmp coord.2.1 (gh_real_comp Z real nb coord.1))
    (zpc_call Z real ad dc th coord spl top card cover eval (gh_real_comp Z real na coord.1)
      coord.2.1 (gh_real_comp Z real ng coord.1) t)

include real ad dc th coord spl top ord eval cmp card cover in
theorem zpc_previous (t : M.Domain) : ZhuPosBinaryTest Z w R κ
    (fun p q => ∃ c, M.mem c R ∧ ∃ x, M.mem x R ∧ GhTagPair Z w R t p c x ∧
      ∃ i, M.mem i η ∧ Rd_entry_d x i F ∧ ∃ j, M.mem j i ∧ GhReply Z w R F P t c j q) := by
  intro α β na nb
  let ok u c x := GhTagPair Z w R t (α u) c x ∧ GhInstructionPrior Z w R η F P t c x (β u)
  have all : ZhuSuslinPC Z w R κ (fun u => ∃ c, M.mem c R ∧ ∃ x, M.mem x R ∧ ok u c x) := by
    refine zpc_ex Z real card coord (body := fun u c => ∃ x, M.mem x R ∧ ok u c x) ?_
    refine zpc_ex Z real card coord (body := fun v x => ok (l v) (r v) x) ?_
    have ll := gh_real_comp Z real coord.1 coord.1
    have rl := gh_real_comp Z real coord.2.1 coord.1
    exact zpc_and Z real card
      (zpc_from_pc Z real ad dc th cover (gh_pc_tag Z real ad dc th coord spl top (gh_real_comp Z real na ll) rl coord.2.1 t))
      (zpc_before Z real ad dc th coord spl top card cover eval cmp rl coord.2.1
        (gh_real_comp Z real nb ll) t)
  apply zpc_congr Z all
  intro x _
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => (gh_instruction_prior_eq Z ord).symm

include real ad dc th coord spl top eval dom card cover in
theorem zpc_final (u t : M.Domain) : ZhuPosBinaryTest Z w R κ
    (fun p q => ∃ c, M.mem c R ∧ GhSplit Z w p u c ∧ ∃ i, M.mem i η ∧ GhReply Z w R F P t c i q) := by
  intro α β na nb
  refine zpc_ex Z real card coord (body := fun x c => GhSplit Z w (α x) u c ∧
    ∃ i, M.mem i η ∧ GhReply Z w R F P t c i (β x)) ?_
  refine zpc_and Z real card
    (zpc_tagged Z real ad dc th coord spl top card cover (gh_real_comp Z real na coord.1) coord.2.1 u) ?_
  apply zpc_congr Z (zpc_ex Z real card coord
    (body := fun y v => (∃i,M.mem i η∧Rd_entry_d v i F) ∧ GhCall Z w R P t (r y) v (β (l y)))
    (zpc_and Z real card (dom coord.2.1)
      (zpc_call Z real ad dc th coord spl top card cover eval (gh_real_comp Z real coord.2.1 coord.1)
        coord.2.1 (gh_real_comp Z real nb (gh_real_comp Z real coord.1 coord.1)) t)))
  intro x xf
  constructor
  · rintro ⟨v,vr,⟨i,ii,vi⟩,call⟩
    exact ⟨i,ii,v,vr,vi,call⟩
  · rintro ⟨i,ii,v,vr,vi,call⟩
    exact ⟨v,vr,⟨i,ii,vi⟩,call⟩

include real ad dc th coord spl top ord eval cmp dom card cover in
theorem zpc_go (a b t u : M.Domain) : ZhuPosBinaryTest Z w R κ (GhGo Z w R η F P a b t u) := by
  intro α β na nb
  exact zpc_or Z real (zpc_expand Z real ad dc th coord spl top card cover a na nb)
    (zpc_or Z real (zpc_collect Z real ad dc th coord spl top card cover eval b na nb)
      (zpc_or Z real (zpc_previous Z real ad dc th coord spl top card cover ord eval cmp t na nb)
        (zpc_final Z real ad dc th coord spl top card cover eval dom u t na nb)))


include real ad dc th np zw coord top base card cover in
theorem zpc_base (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    ZhuSuslinPC Z w R κ (fun x => GhRunBase Z w R N D z (α x) (β x)) := by
  refine zpc_ex Z real card coord (body := fun x v =>
    GhUnpack Z w N (α x) z v ∧ Rd_entry_d v (β x) D) ?_
  exact zpc_and Z real card
    (zpc_from_pc Z real ad dc th cover (gh_pc_start Z real ad dc th np zw top (gh_real_comp Z real na coord.1) coord.2.1))
    (base coord.2.1 (gh_real_comp Z real nb coord.1))

include real ad dc th np zw coord top out edge card cover in
set_option maxHeartbeats 1700000 in
theorem zpc_adjacent (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β)
    (ng : GhRealName (M := M) w γ) :
    ZhuSuslinPC Z w R κ (fun x => ∃ u, M.mem u R ∧ ∃ v, M.mem v R ∧
      GhUnpack Z w N (α x) (δ₀ (β x)) u ∧ GhUnpack Z w N (α x) (δ₀ (γ x)) v ∧
      Rd_entry_d u v E) := by
  let step x u v := GhUnpack Z w N (α x) (δ₀ (β x)) u ∧ GhUnpack Z w N (α x) (δ₀ (γ x)) v ∧
    Rd_entry_d u v E
  refine zpc_ex Z real card coord (body := fun x u => ∃ v, M.mem v R ∧ step x u v) ?_
  refine zpc_ex Z real card coord (body := fun t v => step (l t) (r t) v) ?_
  have ll := gh_real_comp Z real coord.1 coord.1
  have rl := gh_real_comp Z real coord.2.1 coord.1
  have a := gh_real_comp Z real na ll
  exact zpc_and Z real card
    (zpc_from_pc Z real ad dc th cover (gh_pc_lookup Z real ad dc th np zw top out a (gh_real_comp Z real nb ll) rl))
    (zpc_and Z real card
      (zpc_from_pc Z real ad dc th cover (gh_pc_lookup Z real ad dc th np zw top out a (gh_real_comp Z real ng ll) coord.2.1))
      (edge rl coord.2.1))

include real ad dc th np zw coord top out edge card cover in
theorem zpc_edge (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    ZhuSuslinPC Z w R κ (fun x => GhRunEdge Z w R N E (α x) (δ₀ (β x))) := by
  refine zpc_exists_nat Z real card coord zw out (body := fun x j =>
    M.SuccessorOf j (δ₀ (β x)) ∧ ∃ u, M.mem u R ∧ ∃ v, M.mem v R ∧
      GhUnpack Z w N (α x) j u ∧ GhUnpack Z w N (α x) (δ₀ (β x)) v ∧ Rd_entry_d u v E) ?_
  have b := gh_real_comp Z real nb coord.1
  exact zpc_and Z real card
    (zpc_from_pc Z real ad dc th cover (gh_pc_successor Z real ad dc th zw top out coord.2.1 b))
    (zpc_adjacent Z real ad dc th np zw coord top card cover out edge
      (gh_real_comp Z real na coord.1) coord.2.1 b)


include real ad dc th np zw coord spl top out edge card cover in
theorem zpc_edges (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    ZhuSuslinPC Z w R κ (fun x => ∀ i, M.mem i (δ₀ (β x)) → GhRunEdge Z w R N E (α x) i) := by
  have a := gh_real_comp Z real na coord.1
  have b := gh_real_comp Z real nb coord.1
  have p := zpc_or Z real
    (zpc_from_pc Z real ad dc th cover (gh_pc_not Z real ad dc th (gh_pc_less Z real ad dc th zw top out coord.2.1 b)))
    (zpc_edge Z real ad dc th np zw coord top card cover out edge a coord.2.1)
  have q:=zpc_congr Z p (fun _ _=>Iff.intro (fun h a=>h.elim (fun n=>(n a).elim) id) (fun h=>(Classical.em _).elim (fun a=>.inr (h a)) Or.inl))
  apply zpc_congr Z (zpc_all_nat Z real ad dc th card cover coord spl zw out (body := fun x i =>
    M.mem i (δ₀ (β x)) → GhRunEdge Z w R N E (α x) i) q)
  intro x xf
  have bf := nb.2.2 x xf
  have nw := (bf.bound_l (out _ bf)).2
  exact ⟨fun h i hi => h i ((real.1.isOrdinal K).transitive _ nw i hi) hi,fun h i _ => h i⟩

include real ad dc th np zw coord spl top base edge card cover in
set_option maxHeartbeats 1600000 in
theorem zpc_reaches : ZhuPosBinaryTest Z w R κ (GhFiniteRun Z w R N D E z) := by
  intro α β na nb
  obtain ⟨δ₀,out⟩ := gh_digit_read zw
  let ok x s n := GhUnpack Z w N s n (α x) ∧ GhRunBase Z w R N D z s (β x) ∧
    ∀ i, M.mem i n → GhRunEdge Z w R N E s i
  refine zpc_ex Z real card coord (body := fun x s => ∃ n, M.mem n w ∧ ok x s n) ?_
  refine zpc_exists_nat Z real card coord zw out (body := fun u n => ok (l u) (r u) n) ?_
  have ll := gh_real_comp Z real coord.1 coord.1
  have rl := gh_real_comp Z real coord.2.1 coord.1
  exact zpc_and Z real card
    (zpc_from_pc Z real ad dc th cover (gh_pc_lookup Z real ad dc th np zw top out rl coord.2.1 (gh_real_comp Z real na ll)))
    (zpc_and Z real card
      (zpc_base Z real ad dc th np zw coord top card cover base rl (gh_real_comp Z real nb ll))
      (zpc_edges Z real ad dc th np zw coord spl top card cover out edge rl coord.2.1))

include real ad dc th coord spl top base edge card cover in
theorem zpc_program_rows :
    ∃ U, GhProgramRows (M := M) R D E U ∧ ZhuPosBinaryTest Z w R κ (fun p y => Rd_entry_d p y U) := by
  obtain ⟨N,np,_⟩ := gh_pairing_od Z real
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨U,rows,read⟩ := gh_finite_rows Z real np zero zw D E
  refine ⟨U,rows,?_⟩
  intro α β na nb
  apply zpc_congr Z (zpc_reaches Z real ad dc th np zw coord spl top card cover base edge na nb)
  intro x xf
  exact (read _ _ ((real.2 _).mpr (fn0_function_l K (na.2.2 x xf)))
    ((real.2 _).mpr (fn0_function_l K (nb.2.2 x xf)))).symm


include real card cover in
theorem zpc_restrict {rel : M.Domain → M.Domain → Prop}
    (read : ∀ x y, Rd_entry_d x y H ↔ M.mem x R ∧ M.mem y R ∧ rel x y)
    (yes : ZhuPosBinaryTest Z w R κ rel) : ZhuPosBinaryTest Z w R κ (fun x y => Rd_entry_d x y H) := by
  intro α β na nb
  apply zpc_congr Z (yes na nb)
  intro x xf
  have ar := (real.2 _).mpr (fn0_function_l K (na.2.2 x xf))
  have br := (real.2 _).mpr (fn0_function_l K (nb.2.2 x xf))
  exact ((read _ _).trans ((and_iff_right ar).trans (and_iff_right br))).symm

include real ad dc th coord spl top ord eval cmp dom card cover in
set_option maxHeartbeats 1800000 in
theorem zpc_programs (a b t u : M.Domain) :
    ∃ U, GhPrograms Z w R η F P a b t u U ∧ ZhuPosBinaryTest Z w R κ (fun p y => Rd_entry_d p y U) := by
  obtainₛ D,_dr,d := ⟪p,y ∈ R | GhEmit(w,R,a,p,y)⟫ using J
  obtainₛ E,_er,e := ⟪p,q ∈ R | GhGo(w,R,η,F,P,a,b,t,u,p,q)⟫ using J
  have base : ZhuPosBinaryTest Z w R κ (fun p y => Rd_entry_d p y D) :=
    zpc_restrict Z real card cover d (zpc_emit Z real ad dc th coord spl top card cover a)
  have edge : ZhuPosBinaryTest Z w R κ (fun p y => Rd_entry_d p y E) :=
    zpc_restrict Z real card cover e (zpc_go Z real ad dc th coord spl top card cover ord eval cmp dom a b t u)
  obtain ⟨U,h,test⟩ := zpc_program_rows Z real ad dc th coord spl top card cover base edge
  refine ⟨U,fun p y pr yr => (h p y pr yr).trans (or_congr
    ⟨fun m => ((d p y).mp m).2.2,fun m => (d p y).mpr ⟨pr,yr,m⟩⟩ ?_),test⟩
  exact ⟨fun ⟨q,qr,g,r⟩ => ⟨q,qr,((e p q).mp g).2.2,r⟩,
    fun ⟨q,qr,g,r⟩ => ⟨q,qr,(e p q).mpr ⟨pr,qr,g⟩,r⟩⟩

include real ad dc th ord rank cmp onto dom card cover in
theorem zpc_coding :
    ∃ U, ZhuPosBinaryTest Z w R κ (fun p y => Rd_entry_d p y U) ∧
      ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F) →
        GhCoverGoal (M := M) R η F U A := by
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  obtain ⟨P,resp,ev⟩ := gh_pc_responses Z real ad dc th top
  obtain ⟨a,b,t,u,tags⟩ := gh_tags Z real
  obtain ⟨U,prog,test⟩ := zpc_programs Z real ad dc th coord spl top card cover ord ev cmp dom a b t u
  have ops := gh_program_ops Z real tags resp prog ord rank onto
  exact ⟨U,test,fun _ hit => gh_cover_of_ops Z real ord ops hit ad⟩


#print axioms zpc_coding
end UltimateL.RouteCol
