import ColumnZhuBadSourceBranchless
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
local_alias "ent" => image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) ZE.1
local_alias "same" => zhu_same_members_image Z j
local_alias "act" => zhu_diag_active_image Z ZE j
local_alias "edge" => zhu_diag_edge_image Z ZE j
local_alias "np" => zhu_np_image Z ZE j
set_option maxHeartbeats 4500000

include Z ZE in
theorem zhu_bad_target_image (NP one d full marker i:M.Domain):
    ZhuBadTarget Z NP one d full marker i↔
      ZhuBadTarget ZE (j.map NP) (j.map one) (j.map d) (j.map full) (j.map marker) (j.map i):=by
  exact and_congr (act NP one d i) (or_congr (same full one) (edge NP one d i marker))

local_alias "target" => zhu_bad_target_image Z ZE j

include Z ZE in
theorem zhu_bad_guard_image (NP one full marker d e f g r s:M.Domain):
    ZhuBadFiniteGuard Z NP one d e full marker f g r s↔
      ZhuBadFiniteGuard ZE (j.map NP) (j.map one) (j.map d) (j.map e) (j.map full)
        (j.map marker) (j.map f) (j.map g) (j.map r) (j.map s):=by
  constructor
  · rintro ⟨a,c,l,t,u,o,m,b⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i k n x ia ik kn nx
      obtain ⟨i₀,k₀,ik₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full ik
      obtain ⟨n₀,x₀,nx₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full nx
      exact (same _ _).mp (a i₀ k₀ n₀ x₀ ((act _ _ _ _).mpr ia) ik₀ ((np _ _ _ _).mpr kn) nx₀)
    · intro i k n x ia ik kn nx ne
      obtain ⟨i₀,k₀,ik₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full ik
      obtain ⟨n₀,x₀,nx₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full nx
      obtain ⟨ne',eq⟩:=c i₀ k₀ n₀ x₀ ((act _ _ _ _).mpr ia) ik₀ ((np _ _ _ _).mpr kn) nx₀
        (fun h=>ne ((same _ _).mp h))
      exact ⟨fun h=>ne' ((same _ _).mpr h),(same _ _).mp eq⟩
    · intro i k n ia ik kn
      obtain ⟨i₀,k₀,ik₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full ik
      obtain ⟨k₁,n₀,kn₀,ke,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full kn
      have eq:=j.inj ke
      subst k₁
      exact (same _ _).mp (l i₀ k₀ n₀ ((act _ _ _ _).mpr ia) ik₀ kn₀)
    · intro k i n x kt ki ino nx
      obtain ⟨k₀,i₀,ki₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full ki
      obtain ⟨n₀,x₀,nx₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full nx
      exact (same _ _).mp (t k₀ i₀ n₀ x₀ ((target _ _ _ _ _ _).mpr kt) ki₀ ((np _ _ _ _).mpr ino) nx₀)
    · intro k i n kt ki ino
      obtain ⟨k₀,i₀,ki₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full ki
      obtain ⟨i₁,n₀,in₀,ie,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full ino
      have eq:=j.inj ie
      subst i₁
      exact (same _ _).mp (u k₀ i₀ n₀ ((target _ _ _ _ _ _).mpr kt) ki₀ in₀)
    · intro i k p q n h x v ia ka ip kq ikn pqh nx hv ne
      obtain ⟨i₀,p₀,ip₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full ip
      obtain ⟨k₀,q₀,kq₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full kq
      obtain ⟨n₀,x₀,nx₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full nx
      obtain ⟨h₀,v₀,hv₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full hv
      exact (same _ _).symm.trans ((o i₀ k₀ p₀ q₀ n₀ h₀ x₀ v₀ ((act _ _ _ _).mpr ia) ((act _ _ _ _).mpr ka)
        ip₀ kq₀ ((np _ _ _ _).mpr ikn) ((np _ _ _ _).mpr pqh) nx₀ hv₀ (fun h=>ne ((same _ _).mp h))).trans (same _ _))
    · intro k x mk kx ne
      obtain ⟨k₀,x₀,kx₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full kx
      exact (same _ _).mp (m k₀ x₀ ((np _ _ _ _).mpr mk) kx₀ (fun h=>ne ((same _ _).mp h)))
    · intro i x v ix iv
      obtain ⟨i₀,x₀,ix₀,rfl,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full ix
      obtain ⟨i₁,v₀,iv₀,ie,rfl⟩:=image_entry_pull_l K ZE.1 j.map j.inj j.full iv
      have eq:=j.inj ie
      subst i₁
      obtain ⟨ne,eq⟩:=b i₀ x₀ v₀ ix₀ iv₀
      exact ⟨fun h q=>ne ⟨(same _ _).mpr h.1,(same _ _).mpr h.2⟩ ((same _ _).mpr q),
        fun h=>(same _ _).mp (eq (fun q=>h ((same _ _).mp q)))⟩
  · rintro ⟨a,c,l,t,u,o,m,b⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i k n x ia ik kn nx
      exact (same _ _).mpr (a (j.map i) (j.map k) (j.map n) (j.map x) ((act _ _ _ _).mp ia)
        ((ent i k f).mp ik) ((np _ _ _ _).mp kn) ((ent n x e).mp nx))
    · intro i k n x ia ik kn nx ne
      obtain ⟨ne',eq⟩:=c (j.map i) (j.map k) (j.map n) (j.map x) ((act _ _ _ _).mp ia)
        ((ent i k f).mp ik) ((np _ _ _ _).mp kn) ((ent n x e).mp nx) (fun h=>ne ((same _ _).mpr h))
      exact ⟨fun h=>ne' ((same _ _).mp h),(same _ _).mpr eq⟩
    · intro i k n ia ik kn
      exact (same _ _).mpr (l (j.map i) (j.map k) (j.map n) ((act _ _ _ _).mp ia) ((ent i k f).mp ik)
        ((ent k n g).mp kn))
    · intro k i n x kt ki ino nx
      exact (same _ _).mpr (t (j.map k) (j.map i) (j.map n) (j.map x) ((target _ _ _ _ _ _).mp kt)
        ((ent k i g).mp ki) ((np _ _ _ _).mp ino) ((ent n x d).mp nx))
    · intro k i n kt ki ino
      exact (same _ _).mpr (u (j.map k) (j.map i) (j.map n) ((target _ _ _ _ _ _).mp kt) ((ent k i g).mp ki)
        ((ent i n f).mp ino))
    · intro i k p q n h x v ia ka ip kq ikn pqh nx hv ne
      exact (same _ _).trans ((o (j.map i) (j.map k) (j.map p) (j.map q) (j.map n) (j.map h) (j.map x) (j.map v)
        ((act _ _ _ _).mp ia) ((act _ _ _ _).mp ka) ((ent i p f).mp ip) ((ent k q f).mp kq)
        ((np _ _ _ _).mp ikn) ((np _ _ _ _).mp pqh) ((ent n x d).mp nx) ((ent h v e).mp hv)
        (fun h=>ne ((same _ _).mpr h))).trans (same _ _).symm)
    · intro k x mk kx ne
      exact (same _ _).mpr (m (j.map k) (j.map x) ((np _ _ _ _).mp mk) ((ent k x e).mp kx) (fun h=>ne ((same _ _).mpr h)))
    · intro i x v ix iv
      obtain ⟨ne,eq⟩:=b (j.map i) (j.map x) (j.map v) ((ent i x r).mp ix) ((ent i v s).mp iv)
      exact ⟨fun h q=>ne ⟨(same _ _).mp h.1,(same _ _).mp h.2⟩ ((same _ _).mp q),
        fun h=>(same _ _).mpr (eq (fun q=>h ((same _ _).mpr q)))⟩

#print axioms zhu_bad_target_image
#print axioms zhu_bad_guard_image
end UltimateL.RouteCol
