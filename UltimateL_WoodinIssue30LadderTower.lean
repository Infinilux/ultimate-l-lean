import UltimateL_WoodinIssue30SelectedGround
import UltimateL_WoodinIssue30ComparePrefix
/-!
# A concrete tower extension at the chosen bad stage

We realize the generic of the actual cut in the same ambient model.
Its order may be the one occurring in the original formula, with no
reliance on literal uniqueness of binary relation codes.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} {C : M.Models ZFC} {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

open Ultra SmallStep
variable {N K : Structure.{0}} {e : FullMap M N} {j : M.Domain → K.Domain}
  {H G : N.Domain} {δ Q T γ P A R α : M.Domain}

theorem stage_realized (z : N.Models ZF) (e : FullMap M N) (G : N.Domain)
    (Q : M.Domain) : Realized e (StageCut e G Q) := by
  let B := e.map Q
  obtainₛ U, hit := ⟪x ∈ B | x ∈ G⟫ using kp_pair_l (ZF.modelsKP z)
  refine ⟨U,fun x => (hit x).trans ?_⟩
  constructor
  · rintro ⟨h,hg⟩
    obtain ⟨p,hp,rfl⟩ := (e.full Q x).mp h
    exact ⟨p,⟨hg,hp⟩,rfl⟩
  · rintro ⟨p,⟨hg,hp⟩,rfl⟩
    exact ⟨e.mem.mpr hp,hg⟩

theorem stage_view (hw : M.IsOmega w) (wd : Woodin_d I δ)
    (rank : V_d I δ V) (car : Ct_carrier_d I w V Q)
    (ord : ∀ p q, Entry_d M p q T ↔ M.mem p Q ∧ M.mem q Q ∧ Ft_le_d p q)
    {g : M.Domain → Prop} (gen : Generic_d M Q T Q g) :
    ∃ v : TowerView C w δ V Q g, v.order = T := by
  obtain ⟨n,_,hn,nd,reg,_⟩ := wd
  obtain rfl := hn.eq_l Z.1 hw
  have po := ct_order_l Z car ord
  obtain ⟨a,ha,top⟩ := ct_top_l C hw reg.isLimitOrdinal rank car ord
  obtain ⟨p,hp⟩ := gen.inhabited
  have ga := gen.upward p a hp ha (top p (gen.proper p hp).1)
  obtain ⟨i,c,full,inj⟩ := check_map_l po Z gen ga
  exact ⟨⟨hw,nd,reg.isLimitOrdinal,rank,car,T,ord,po,gen,a,top,ga,⟨i,inj,full⟩,c⟩,rfl⟩

variable (s : Ladder k e j w Λ b X H G)

include s in
theorem Ladder.view (hw : M.IsOmega w) (sd : StageWoodin k δ)
    (dl : M.mem δ Λ) (rank : V_d I δ V) (car : Ct_carrier_d I w V Q)
    (ord : ∀ p q, Entry_d M p q T ↔ M.mem p Q ∧ M.mem q Q ∧ Ft_le_d p q)
    (hit : M.mem b Q) :
    ∃ v : TowerView C w δ V Q (StageCut e G Q), v.order = T := by
  have av := ((car b).mp hit).1.1
  obtain ⟨_,_,_,_,reg,_⟩ := sd.1
  obtain ⟨a,B,ad,rB,bB⟩ := (ZF.v_limit_mem_l I Z rank reg.isLimitOrdinal.2.2 b).mp av
  have sub : M.MemberSubset X B := by
    intro z hz
    obtain ⟨y,hy,zy⟩ := (s.support z).mp hz
    exact v_transitive_l I rB y (v_transitive_l I rB b bB y hy) z zy
  have xv := v_subset_mem_l I rank (ZF.v_mem_l I Z rB rank ad) sub
  obtain ⟨Q',S,⟨V',rv,c',entry⟩,g⟩ := s.atStage δ dl
    ⟨sd,fun D d => ZF.v_unique_l I Z rank d ▸ xv⟩
  obtain rfl := ZF.v_unique_l I Z rank rv
  have eq : Q = Q' := Z.1.eq_of_same_members _ _ (fun p => (car p).trans (c' p).symm)
  subst Q'
  have law p q := (ord p q).trans (entry p q).symm
  apply stage_view hw sd.1 rank car ord
  refine ⟨g.proper,g.inhabited,?_,?_,?_⟩
  · exact fun p q gp hq pq => g.upward p q gp hq ((law p q).mp pq)
  · intro p q gp gq
    obtain ⟨r,gr,rp,rq⟩ := g.directed p q gp gq
    exact ⟨r,gr,(law _ _).mpr rp,(law _ _).mpr rq⟩
  · intro p gp D dense
    apply g.meets p gp D
    intro q hq
    obtain ⟨r,⟨hr,nr,rq⟩,rd⟩ := dense q ⟨hq.1,hq.2.1,(law _ _).mpr hq.2.2⟩
    exact ⟨r,⟨hr,nr,(law _ _).mp rq⟩,rd⟩

#print axioms stage_realized
#print axioms stage_view
#print axioms Ladder.view
end UltimateL.Intro.WeakCollapse.Steel66
