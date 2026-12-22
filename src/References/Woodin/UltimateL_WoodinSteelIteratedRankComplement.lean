import UltimateL_WoodinSteelBoundedTwoStep

/-! A single actual complement in the numbering extension works throughout
the whole class of further forcings on carriers in its V_{j(L)}. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u v z
private theorem projected_iso {A : Structure.{u}} {D : Structure.{v}} (Z : A.Models ZF)
    (W : D.Models ZF) (f : FullMap A D) (sur : Function.Surjective f.map)
    {w P Q F T x : A.Domain} (pair : A.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q w P) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) w w Q F T x ↔
      Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (f.map w) (f.map w) (f.map Q) (f.map F) (f.map T) (f.map x) := by
  obtain ⟨iv,r⟩ := Classical.axiomOfChoice sur
  have l v : iv (f.map v) = v := f.inj (r _)
  let g : FullMap D A := ⟨iv,fun v t eq => (r v).symm.trans ((congrArg f.map eq).trans (r t)),fun v t => by
    refine ⟨fun ht => ⟨f.map t,?_,l t⟩,?_⟩
    · simpa only [r] using (f.mem.mpr ht)
    · rintro ⟨y,hy,rfl⟩
      exact f.mem.mp (by simpa only [r] using hy)⟩
  have qr := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) f.map f.inj f.full pair
  refine ⟨Tp_projection_d.image_l Z W f.map f.inj f.full pair,?_⟩
  intro pr
  simpa only [g,l] using Tp_projection_d.image_l W Z g.map g.inj g.full qr pr

variable {M : Structure.{u}} {N : Structure.{v}} (CM : M.Models ZFC) (CN : N.Models ZFC) (b : FullMap M N)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "W" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {B R : N.Domain} (O : Cond_order_d N B R B) {g : N.Domain → Prop} (gen : Generic_d N B R B g)
local_alias "E" => extension_l N W B R B g
local_alias "WE" => preserves_zf_l O W gen
local_alias "JE" => kp_pair_l (ZF.modelsKP WE)

theorem steel_iterated_rank_complement
    (j : FullMap N E) (jg : ∀ y, Gval_d N B R B g y (j.map y))
    {w P Q T A κ θ U C J₀ Λ β zero : M.Domain} {X V F i L VL : N.Domain}
    {L₀ idx Y D VL' : E.Domain}
    (carrier : ∀ y, N.mem y X ↔ ∃ a, b.map a = y)
    (hw : M.IsOmega w) (inh : ∃ x, M.mem x P)
    (pool : Rq_complete_pool_d w P κ U) (old : Rq_pool_quotients_d Z w P θ U C J₀)
    (pair : M.IsCartesianProduct I Q w P) (words : Fseq_space_d I w Q A) (tree : Tree_d A T)
    (card : M.IsCardinal I θ) (wκ : M.mem w κ) (κθ : M.mem κ θ)
    (βθ : M.mem β θ) (size : M.CardinalLessOrEqual I A β)
    (zeroΛ : M.mem zero Λ) (bound : ∀ u a, Rq_label_bound_d J₀ u a → M.mem a Λ)
    (win : PositiveWindow (M:=N) (b.map w) (b.map P) (b.map Q) (b.map T)
      (b.map P) (b.map Q) (b.map T) V F i)
    (sub : N.MemberSubset V (b.map U))
    (ws : Fseq_space_d JE (j.map (b.map w)) (j.map V) L₀)
    (ix : E.IsSetInjectionFromTo JE idx L₀ (j.map (b.map w)))
    (prod : E.IsCartesianProduct JE Y (j.map (b.map w)) (j.map (b.map Λ)))
    (wsY : Fseq_space_d JE (j.map (b.map w)) Y D)
    (wl : N.mem (b.map w) L) (cardL : N.IsCardinal J L) (rank : V_d J L VL) (bV : N.mem B VL)
    (budget : ∀ C S, N.mem C VL → N.mem S VL → Cond_order_d N C S C →
      ∃ C₀ S₀ μ, b.map C₀ = C ∧ b.map S₀ = S ∧ Cond_order_d M C₀ S₀ C₀ ∧
        M.IsInfiniteCardinal I w μ ∧ M.mem μ κ ∧ SubsetCover b μ ∧ M.CardinalLessOrEqual I C₀ μ)
    (rankE : V_d JE (j.map L) VL') :
    ∃ S, Tree_d D S ∧ ∀ P₂ Q₂, E.mem P₂ VL' → ∀ (order : Cond_order_d E P₂ Q₂ P₂)
      (H : E.Domain → Prop) (h : Generic_d E P₂ Q₂ P₂ H)
      (s : FullMap E (extension_l E WE P₂ Q₂ P₂ H)),
      (∀ a, Gval_d E P₂ Q₂ P₂ H a (s.map a)) →
      let K := kp_pair_l (ZF.modelsKP (preserves_zf_l order WE h))
      ∀ x, Fn0_d (s.map (j.map (b.map w))) (s.map (j.map (b.map w))) x →
        (Tp_projection_d K (s.map (j.map (b.map w))) (s.map (j.map (b.map w))) (s.map Y) (s.map D) (s.map S) x ↔
         ¬ Tp_projection_d K (s.map (j.map (b.map w))) (s.map (j.map (b.map w)))
           (s.map (j.map (b.map Q))) (s.map (j.map (b.map A))) (s.map (j.map (b.map T))) x) := by
  let cj := b.composed j
  obtain ⟨S,tr,read⟩ := steel_mixed_tree_after_full_copy Z WE cj (Q:=Q) (T:=T) (idx:=idx) hw inh old
    ((image_subset_iff_l j.map j.inj j.full).mpr sub) prod wsY
  have ω := image_omega_kp_l b.map b.inj b.full Z (ZF.modelsKP W) hw
  have ωE := image_omega_kp_l j.map j.inj j.full W (ZF.modelsKP WE) ω
  refine ⟨S,tr,?_⟩
  intro P₂ Q₂ pV order H h s sg K x fx
  obtain ⟨C',S',cV,sV,ord,steps⟩ := steel_bounded_two_step W O gen ω wl cardL rank bV j jg rankE pV order
  obtain ⟨C₀,S₀,μ,rfl,rfl,nord,inf,μκ,closed,small⟩ := budget C' S' cV sV ord
  obtain ⟨G,gg,iso⟩ := steps H h
  obtain ⟨k,a,f,s',kg,comm,onto,fc,sg'⟩ := steel_two_step_square W O gen j order h ord gg iso
  have se : s'.map = s.map := funext fun z => (sg' z).unique_l order WE h (sg z)
  rw [se] at fc
  let Z₁ := preserves_zf_l ord W gg
  let Z₂ := preserves_zf_l order WE h
  let ck := b.composed k
  obtain ⟨y,rfl⟩ := onto x
  have fy : Fn0_d (a.map (cj.map w)) (a.map (cj.map w)) y :=
    (image_fn0_weak_iff_l (ZF.modelsKP Z₁) Z₂.1 f.map f.inj f.full).mpr (by simpa only [cj,FullMap.composed,fc] using fx)
  have fw := image_fseq_l WE Z₁ a.map a.inj a.full ωE
    (image_omega_kp_l a.map a.inj a.full WE (ZF.modelsKP Z₁) ωE) ws
  have ix' := image_injection_l (hEN:=Z₁.1) (hPN:=KP.exists_pair (ZF.modelsKP Z₁)) a.map a.inj a.full ix
  have laws := steel_common_probe_exact_labels CM CN b nord gg k kg carrier closed hw inf inh pool old pair words tree
    card wκ μκ κθ small βθ size zeroΛ bound win sub (a.map L₀) (a.map idx)
    (by simpa only [FullMap.composed,comm] using! fw) (by simpa only [FullMap.composed,comm] using! ix') y
    (by simpa only [cj,FullMap.composed,comm] using! fy)
  have neg := read Z₁ a y fy
  have agree : Tp_projection_d (kp_pair_l (ZF.modelsKP Z₁)) (a.map (cj.map w)) (a.map (cj.map w))
      (a.map Y) (a.map D) (a.map S) y ↔ ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP Z₁))
        (a.map (cj.map w)) (a.map (cj.map w)) (a.map (cj.map Q)) (a.map (cj.map A)) (a.map (cj.map T)) y := by
    exact neg.trans (by simpa only [cj,FullMap.composed,comm] using! laws.symm)
  have nprod := image_product_l (hEN:=Z₁.1) (hPN:=KP.exists_pair (ZF.modelsKP Z₁)) a.map a.inj a.full prod
  let d := cj.composed a
  have pprod := image_product_l (hEN:=Z₁.1) (hPN:=KP.exists_pair (ZF.modelsKP Z₁)) d.map d.inj d.full pair
  have nabs := projected_iso Z₁ Z₂ f onto (F:=a.map D) (T:=a.map S) (x:=y) nprod
  have pabs := projected_iso Z₁ Z₂ f onto (F:=d.map A) (T:=d.map T) (x:=y) pprod
  simpa only [d,cj,FullMap.composed,fc] using! nabs.symm.trans (agree.trans (not_congr pabs))

#print axioms steel_iterated_rank_complement
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
