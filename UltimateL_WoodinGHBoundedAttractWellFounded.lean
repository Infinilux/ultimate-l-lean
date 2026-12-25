import UltimateL_WoodinGHBoundedAttractBound

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


variable {l c η V : M.Domain}

set_predicate GhAttractDiagonal / ghAttractDiagonal_m (R p) in M :=
  ⟪∃ z ∈ R, kpair0_sat_l(p,z,z)⟫

include Z in
theorem gh_attract_diagonal (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S)
    (lev : Ja_d (M:=M) S β U) (ru : M.mem R U) :
    ∃ V, M.mem V U ∧ ∀ z y, M.mem z R → M.mem y R → (Rd_entry_d z y V ↔ z=y) := by
  obtain ⟨D,du,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim lev) ru ru
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ ghAttractDiagonal_m (.bound 1) .newest
    delta0 := deltaₛ Formula.IsDelta0.existsMem _ (kpair0_delta_l ..) }
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  obtain ⟨V,vu,cut⟩ := plain_jensen_limit_separation Z lim tr lev du φ ρ (fun _ => ru)
  have law p : M.mem p V ↔ M.mem p D ∧ GhAttractDiagonal (M:=M) R p := by
    rw [cut]
    simp only [φ,schema_read,ghAttractDiagonal_sat_l Z.1]
    rfl
  refine ⟨V,vu,fun z y zr _ => ?_⟩
  constructor
  · rintro ⟨p,hp,pv⟩
    obtain ⟨_,u,_,pu⟩ := (law p).mp pv
    obtain ⟨zu,yu⟩ := J.injective hp pu
    exact zu.trans yu.symm
  rintro rfl
  obtain ⟨p,hp⟩ := J.total z z
  exact ⟨p,hp,(law p).mpr ⟨(prod p).mpr ⟨z,zr,z,zr,hp⟩,z,zr,hp⟩⟩

/-- The ordinary rank equation, without a linearity or a transitivity
hypothesis. A predecessor may skip ordinals, but their successors
must be cofinal in the rank of this node. -/
def GhAttractRank (R W F : M.Domain) : Prop :=
  ∀ u i, M.mem u R → Rd_entry_d u i F →
    (∀ y, M.mem y R → Rd_entry_d y u W → ∃ j, M.mem j i ∧ Rd_entry_d y j F) ∧
    ∀ j, M.mem j i → ∃ y, M.mem y R ∧ Rd_entry_d y u W ∧
      ∃ k, Rd_entry_d y k F ∧ ¬ M.mem k j

include Z in
set_option maxHeartbeats 1600000 in
theorem gh_attract_trim (rud : Rd_closed_d U) (ru : M.mem R U) (bu : M.mem b U)
    (gu : M.mem G U) (oz : M.IsOrdinal ζ) (bz : M.mem b ζ)
    (rows : GhAttractRows (M:=M) R W V G ζ) (bound : ∀ y i, M.mem y R → M.mem i ζ →
      Rd_entry_d y i G → M.mem i b) (diag : ∀ z y, M.mem z R → M.mem y R →
      (Rd_entry_d z y V ↔ z=y)) (wf : Wf_rel_d (M:=M) R W) :
    ∃ F, M.mem F U ∧ M.IsSetFunctionFromTo J F R b ∧ GhAttractRank (M:=M) R W F := by
  have total u (ur : M.mem u R) : ∃ i, M.mem i b ∧ Rd_entry_d u i G := by
    obtainₛ X,hit := ⟪x ∈ R | ¬ GhAttractHit(b,G,x)⟫
    apply Classical.byContradiction
    intro miss
    obtain ⟨v,vx,mn⟩ := wf X (fun y yx => ((hit y).mp yx).1) ⟨u,(hit u).mpr ⟨ur,miss⟩⟩
    obtain ⟨vr,vn⟩ := (hit v).mp vx
    have vb : Rd_entry_d v b G := by
      refine (rows b bz v vr).mpr ⟨fun i ib vi => vn ⟨i,ib,vi⟩,?_⟩
      intro y yr yv
      exact ⟨y,yr,(diag y y yr yr).mpr rfl,Classical.byContradiction fun bad =>
        mn y ((hit y).mpr ⟨yr,bad⟩) yv⟩
    exact KP.mem_irrefl_d K b (bound v b vr bz vb)
  obtain ⟨P,pu,prod⟩ := gh_club_product Z rud ru bu
  obtain ⟨D,du,diff⟩ := rud.exists_l K .diff pu gu pu
  obtain ⟨F,fu,filt⟩ := rud.exists_l K .diff pu du pu
  have law p : M.mem p F ↔ M.mem p P ∧ M.mem p G := (filt p).trans
    ⟨fun ⟨pp,nd⟩ => ⟨pp,Classical.byContradiction fun ng => nd ((diff p).mpr ⟨pp,ng⟩)⟩,
      fun ⟨pp,pg⟩ => ⟨pp,fun pd => ((diff p).mp pd).2 pg⟩⟩
  have edge u i : Rd_entry_d u i F ↔ M.mem u R ∧ M.mem i b ∧ Rd_entry_d u i G := by
    constructor
    · rintro ⟨p,hp,pf⟩
      obtain ⟨pp,pg⟩ := (law p).mp pf
      obtain ⟨v,vr,j,jb,hp'⟩ := (prod p).mp pp
      obtain ⟨rfl,rfl⟩ := J.injective hp hp'
      exact ⟨vr,jb,p,hp,pg⟩
    rintro ⟨ur,ib,p,hp,pg⟩
    exact ⟨p,hp,(law p).mpr ⟨(prod p).mpr ⟨u,ur,i,ib,hp⟩,pg⟩⟩
  have ff : M.IsSetFunctionFromTo J F R b := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro p pf
      obtain ⟨v,_,j,_,h⟩ := (prod p).mp ((law p).mp pf).1
      exact ⟨v,j,h⟩
    · intro u i j ui uj
      obtain ⟨ur,ib,gi⟩ := (edge u i).mp ui
      obtain ⟨_,jb,gj⟩ := (edge u j).mp uj
      exact gh_attract_single Z oz rows ur (oz.transitive b bz i ib) (oz.transitive b bz j jb) gi gj
    · intro u
      refine ⟨?_,fun ⟨i,ui⟩ => ((edge u i).mp ui).1⟩
      intro ur
      obtain ⟨i,ib,gi⟩ := total u ur
      exact ⟨i,(edge u i).mpr ⟨ur,ib,gi⟩⟩
    intro u ur
    obtain ⟨i,ib,gi⟩ := total u ur
    exact ⟨i,ib,(edge u i).mpr ⟨ur,ib,gi⟩⟩
  refine ⟨F,fu,ff,fun u i ur ui => ?_⟩
  obtain ⟨_,ib,gi⟩ := (edge u i).mp ui
  have iz := oz.transitive _ bz _ ib
  have row := (rows i iz u ur).mp gi
  constructor
  · intro y yr yu
    obtain ⟨z,zr,zy,j,ji,zj⟩ := row.2 y yr yu
    obtain rfl := (diag z y zr yr).mp zy
    exact ⟨j,ji,(edge z j).mpr ⟨zr,(oz.mem bz).transitive _ ib _ ji,zj⟩⟩
  intro j ji
  apply Classical.byContradiction
  intro fail
  apply row.1 j ji
  refine (rows j (oz.transitive i iz j ji) u ur).mpr
    ⟨fun k kj uk => row.1 k ((oz.mem iz).transitive j ji k kj) uk,?_⟩
  intro y yr yu
  obtain ⟨k,_,yk⟩ := ff.2.2 y yr
  have kj : M.mem k j := Classical.byContradiction fun bad => fail ⟨y,yr,yu,k,yk,bad⟩
  exact ⟨y,yr,(diag y y yr yr).mpr rfl,k,kj,((edge y k).mp yk).2.2⟩

#print axioms gh_attract_diagonal
#print axioms gh_attract_trim
end UltimateL.Intro.RankMarker
